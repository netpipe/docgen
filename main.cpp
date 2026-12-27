#include <QApplication>
#include <QMainWindow>
#include <QTreeWidget>
#include <QTreeWidgetItem>
#include <QLineEdit>
#include <QPlainTextEdit>
#include <QTextBrowser>
#include <QPushButton>
#include <QFileDialog>
#include <QMessageBox>
#include <QStatusBar>
#include <QMenuBar>
#include <QMenu>
#include <QAction>
#include <QToolBar>
#include <QSplitter>
#include <QVBoxLayout>
#include <QHBoxLayout>
#include <QLabel>
#include <QScrollArea>
#include <QTabWidget>
#include <QHeaderView>
#include <QAbstractItemView>
#include <QRegularExpression>
#include <QFile>
#include <QDir>
#include <QDirIterator>
#include <QFileInfo>
#include <QCryptographicHash>
#include <QDateTime>
#include <QSqlDatabase>
#include <QSqlQuery>
#include <QSqlError>
#include <QJsonDocument>
#include <QJsonObject>
#include <QJsonArray>
#include <QJsonParseError>
#include <QSet>
#include <QMap>
#include <QMultiMap>
#include <algorithm>

// ============================================================
// Data structures
// ============================================================

struct ParamInfo
{
    QString name;
    QString type;
    QString defaultValue;
};

struct SymbolInfo
{
    QString id;
    QString filePath;
    int line = 0;
    QString kind;
    QString name;
    QString returnType;
    QList<ParamInfo> params;
    QString signature;
    QString snippet;
    QString existingComment;
};

struct UserDoc
{
    QString brief;
    QString details;
    QString returnDoc;
    QMap<QString, QString> params;
};

// ============================================================
// Small helpers
// ============================================================

static QString normalizeWs(const QString &s)
{
    static QRegularExpression wsRx(QString::fromLatin1(R"rx(\s+)rx"));
    QString t = s;
    t.replace(wsRx, QStringLiteral(" "));
    return t.trimmed();
}

static QString stripComments(const QString &code)
{
    QString out;
    out.reserve(code.size());

    bool inBlock = false;
    bool inLine = false;
    bool inString = false;
    bool inChar = false;

    for (int i = 0; i < code.size(); ++i) {
        QChar c = code[i];
        QChar n = (i + 1 < code.size()) ? code[i + 1] : QChar();

        if (inBlock) {
            if (c == QLatin1Char('*') && n == QLatin1Char('/')) {
                inBlock = false;
                ++i;
                out += QLatin1Char(' ');
            } else if (c == QLatin1Char('\n')) {
                out += QLatin1Char('\n');
            }
            continue;
        }

        if (inLine) {
            if (c == QLatin1Char('\n')) {
                inLine = false;
                out += QLatin1Char('\n');
            }
            continue;
        }

        if (inString) {
            out += c;
            if (c == QLatin1Char('\\') && i + 1 < code.size()) {
                out += code[++i];
            } else if (c == QLatin1Char('"')) {
                inString = false;
            }
            continue;
        }

        if (inChar) {
            out += c;
            if (c == QLatin1Char('\\') && i + 1 < code.size()) {
                out += code[++i];
            } else if (c == QLatin1Char('\'')) {
                inChar = false;
            }
            continue;
        }

        if (c == QLatin1Char('/') && n == QLatin1Char('*')) {
            inBlock = true;
            ++i;
            out += QLatin1Char(' ');
            continue;
        }

        if (c == QLatin1Char('/') && n == QLatin1Char('/')) {
            inLine = true;
            ++i;
            continue;
        }

        if (c == QLatin1Char('"')) {
            inString = true;
            out += c;
            continue;
        }

        if (c == QLatin1Char('\'')) {
            inChar = true;
            out += c;
            continue;
        }

        out += c;
    }

    return out;
}

static QStringList splitTopLevel(const QString &s)
{
    QStringList out;
    QString cur;

    int paren = 0;
    int bracket = 0;
    int brace = 0;
    int angle = 0;

    bool inString = false;
    bool inChar = false;

    for (int i = 0; i < s.size(); ++i) {
        QChar c = s[i];

        if (inString) {
            cur += c;
            if (c == QLatin1Char('\\') && i + 1 < s.size()) {
                cur += s[++i];
            } else if (c == QLatin1Char('"')) {
                inString = false;
            }
            continue;
        }

        if (inChar) {
            cur += c;
            if (c == QLatin1Char('\\') && i + 1 < s.size()) {
                cur += s[++i];
            } else if (c == QLatin1Char('\'')) {
                inChar = false;
            }
            continue;
        }

        if (c == QLatin1Char('"')) {
            inString = true;
            cur += c;
            continue;
        }

        if (c == QLatin1Char('\'')) {
            inChar = true;
            cur += c;
            continue;
        }

        if (c == QLatin1Char('(')) {
            ++paren;
        } else if (c == QLatin1Char(')')) {
            if (paren > 0) --paren;
        } else if (c == QLatin1Char('[')) {
            ++bracket;
        } else if (c == QLatin1Char(']')) {
            if (bracket > 0) --bracket;
        } else if (c == QLatin1Char('{')) {
            ++brace;
        } else if (c == QLatin1Char('}')) {
            if (brace > 0) --brace;
        } else if (c == QLatin1Char('<')) {
            ++angle;
        } else if (c == QLatin1Char('>')) {
            if (angle > 0) --angle;
        }

        if (c == QLatin1Char(',') && paren == 0 && bracket == 0 && brace == 0 && angle == 0) {
            out.append(cur.trimmed());
            cur.clear();
            continue;
        }

        cur += c;
    }

    if (!cur.trimmed().isEmpty())
        out.append(cur.trimmed());

    return out;
}

static QList<ParamInfo> parseParams(const QString &paramStr)
{
    QList<ParamInfo> result;

    QString args = paramStr.trimmed();
    if (args.isEmpty() || args == QLatin1String("void"))
        return result;

    static QRegularExpression nameRx(
        QString::fromLatin1(R"rx((.*[\s\*&])([A-Za-z_]\w*)\s*$)rx"));

    const QStringList parts = splitTopLevel(args);

    for (const QString &part : parts) {
        QString p = normalizeWs(part);
        if (p.isEmpty() || p == QLatin1String("void"))
            continue;

        ParamInfo pi;

        int eq = p.indexOf(QLatin1Char('='));
        if (eq >= 0) {
            pi.defaultValue = p.mid(eq + 1).trimmed();
            p = p.left(eq).trimmed();
        }

        pi.type = p;

        QRegularExpressionMatch m = nameRx.match(p);
        if (m.hasMatch()) {
            pi.type = normalizeWs(m.captured(1));
            pi.name = m.captured(2);
        }

        result.append(pi);
    }

    return result;
}

static QString extractCommentBefore(const QStringList &lines, int index)
{
    int i = index - 1;

    // skip at most one blank line
    if (i >= 0 && lines[i].trimmed().isEmpty())
        --i;

    QStringList block;

    while (i >= 0) {
        QString t = lines[i].trimmed();
        if (t.startsWith(QLatin1String("//")) ||
            t.startsWith(QLatin1String("/*")) ||
            t.startsWith(QLatin1String("*/")) ||
            t.startsWith(QLatin1String("*"))) {
            block.prepend(lines[i].trimmed());
            --i;
        } else {
            break;
        }
    }

    return block.join(QLatin1String("\n")).trimmed();
}

static QString makeSnippet(const QStringList &lines, int start, int end)
{
    QStringList snip;
    for (int i = start; i <= end && i < lines.size(); ++i)
        snip << lines[i].trimmed();

    QString s = snip.join(QLatin1Char(' '));
    if (s.length() > 500)
        s = s.left(500) + QLatin1String("...");

    return s;
}

static bool isControlKeyword(const QString &word)
{
    static const QSet<QString> keywords = {
        QStringLiteral("if"), QStringLiteral("else"), QStringLiteral("for"),
        QStringLiteral("while"), QStringLiteral("do"), QStringLiteral("switch"),
        QStringLiteral("case"), QStringLiteral("default"), QStringLiteral("break"),
        QStringLiteral("continue"), QStringLiteral("return"), QStringLiteral("goto"),
        QStringLiteral("new"), QStringLiteral("delete"), QStringLiteral("throw"),
        QStringLiteral("try"), QStringLiteral("catch"), QStringLiteral("sizeof"),
        QStringLiteral("alignof"), QStringLiteral("decltype"), QStringLiteral("typeid"),
        QStringLiteral("static_cast"), QStringLiteral("dynamic_cast"),
        QStringLiteral("reinterpret_cast"), QStringLiteral("const_cast"),
        QStringLiteral("noexcept"), QStringLiteral("and"), QStringLiteral("or"),
        QStringLiteral("not")
    };

    return keywords.contains(word);
}

static QString cleanReturnType(QString type)
{
    static const QStringList specifiers = {
        QStringLiteral("static"),
        QStringLiteral("inline"),
        QStringLiteral("extern"),
        QStringLiteral("virtual"),
        QStringLiteral("explicit"),
        QStringLiteral("constexpr"),
        QStringLiteral("friend"),
        QStringLiteral("mutable"),
        QStringLiteral("register")
    };

    for (const QString &s : specifiers) {
        QRegularExpression rx(QStringLiteral("\\b") + s + QStringLiteral("\\b\\s*"));
        type.replace(rx, QString());
    }

    return normalizeWs(type);
}

static bool looksLikeDeclaration(const QString &line)
{
    QString t = line.trimmed();
    if (t.isEmpty())
        return false;

    if (t.startsWith(QLatin1Char('#')))
        return false;

    if (t.startsWith(QLatin1String("//")) ||
        t.startsWith(QLatin1String("/*")) ||
        t.startsWith(QLatin1String("*"))) {
        return false;
    }

    if (t.startsWith(QLatin1String("namespace")) ||
        t.startsWith(QLatin1String("using")) ||
        t.startsWith(QLatin1String("case ")) ||
        t.startsWith(QLatin1String("default:")) ||
        t.startsWith(QLatin1String("public:")) ||
        t.startsWith(QLatin1String("private:")) ||
        t.startsWith(QLatin1String("protected:"))) {
        return false;
    }

    if (t.startsWith(QLatin1Char('{')) || t.startsWith(QLatin1Char('}')))
        return false;

    static const QSet<QString> keywords = {
        QStringLiteral("if"), QStringLiteral("else"), QStringLiteral("for"),
        QStringLiteral("while"), QStringLiteral("do"), QStringLiteral("switch"),
        QStringLiteral("case"), QStringLiteral("default"), QStringLiteral("break"),
        QStringLiteral("continue"), QStringLiteral("return"), QStringLiteral("goto"),
        QStringLiteral("throw"), QStringLiteral("try"), QStringLiteral("catch"),
        QStringLiteral("new"), QStringLiteral("delete")
    };

    static QRegularExpression firstWordRx(
        QString::fromLatin1(R"rx(^[A-Za-z_]\w*)rx"));

    QRegularExpressionMatch m = firstWordRx.match(t);
    if (m.hasMatch() && keywords.contains(m.captured(0)))
        return false;

    int paren = t.indexOf(QLatin1Char('('));
    if (paren < 0)
        return false;

    int eq = t.indexOf(QLatin1Char('='));
    if (eq >= 0 && eq < paren)
        return false;

    QString before = t.left(paren);
    if (before.contains(QLatin1String("<<")) ||
        before.contains(QLatin1String(">>")) ||
        before.contains(QLatin1String("==")) ||
        before.contains(QLatin1String("!=")) ||
        before.contains(QLatin1String("&&")) ||
        before.contains(QLatin1String("||")) ||
        before.contains(QLatin1Char('.')) ||
        before.contains(QLatin1String("->"))) {
        return false;
    }

    return true;
}

static bool buildStatement(const QStringList &lines, int start, QString &stmt, int &endLine)
{
    QString accum;
    int max = qMin(lines.size(), start + 50);

    for (int j = start; j < max; ++j) {
        accum += lines[j];
        accum += QLatin1Char('\n');

        QString clean = stripComments(accum);

        int paren = 0;
        bool inString = false;
        bool inChar = false;

        for (int k = 0; k < clean.size(); ++k) {
            QChar c = clean[k];

            if (inString) {
                if (c == QLatin1Char('\\') && k + 1 < clean.size())
                    ++k;
                else if (c == QLatin1Char('"'))
                    inString = false;
                continue;
            }

            if (inChar) {
                if (c == QLatin1Char('\\') && k + 1 < clean.size())
                    ++k;
                else if (c == QLatin1Char('\''))
                    inChar = false;
                continue;
            }

            if (c == QLatin1Char('"')) {
                inString = true;
                continue;
            }

            if (c == QLatin1Char('\'')) {
                inChar = true;
                continue;
            }

            if (c == QLatin1Char('(')) {
                ++paren;
            } else if (c == QLatin1Char(')')) {
                if (paren > 0) --paren;
            } else if ((c == QLatin1Char(';') || c == QLatin1Char('{')) && paren == 0) {
                stmt = clean;
                endLine = j;
                return true;
            }
        }
    }

    stmt = stripComments(accum);
    endLine = max - 1;
    return stmt.contains(QLatin1Char('('));
}

static QString makeSymbolId(const QString &filePath,
                            const QString &kind,
                            const QString &name,
                            const QString &signature)
{
    QString key = filePath + QLatin1Char('|') +
                  kind + QLatin1Char('|') +
                  name + QLatin1Char('|') +
                  signature;

    return QString::fromLatin1(
        QCryptographicHash::hash(key.toUtf8(), QCryptographicHash::Sha1).toHex());
}

// ============================================================
// Parser
// ============================================================

static QList<SymbolInfo> parseCppFile(const QString &filePath, QString *error = nullptr)
{
    QList<SymbolInfo> result;

    QFile f(filePath);
    if (!f.open(QIODevice::ReadOnly | QIODevice::Text)) {
        if (error)
            *error = f.errorString();
        return result;
    }

    QString absPath = QFileInfo(filePath).absoluteFilePath();
    QString text = QString::fromUtf8(f.readAll());
    QStringList lines = text.split(QLatin1Char('\n'));

    static QRegularExpression macroRx(
        QString::fromLatin1(R"rx(^\s*#\s*define\s+([A-Za-z_]\w*)(\(([^)]*)\))?\s*(.*$))rx"));

    static QRegularExpression typeRx(
        QString::fromLatin1(R"rx(^\s*(?:template\s*<[^>]*>\s*)?(class|struct|union|enum)\s+(?:(class|struct)\s+)?([A-Za-z_]\w*))rx"));

    static QRegularExpression typedefRx(
        QString::fromLatin1(R"rx(^\s*typedef\s+(.+?)\s+([A-Za-z_]\w*)\s*;)rx"));

    static QRegularExpression functionRx(
        QString::fromLatin1(R"rx(^\s*((?:[A-Za-z_][\w:<>,\s\*&]*?)[\s\*&]+)?([A-Za-z_][\w:~]*|operator\s*\(\))\s*\((.*)\)\s*(?:const\b)?\s*(?:noexcept\b)?\s*(?:override\b)?\s*(?:final\b)?\s*(?:=\s*(?:0|default|delete)\s*)?[;{]\s*$)rx"),
        QRegularExpression::DotMatchesEverythingOption);

    for (int i = 0; i < lines.size(); ++i) {
        QString origTrim = lines[i].trimmed();

        if (origTrim.isEmpty())
            continue;

        if (origTrim.startsWith(QLatin1String("//")) ||
            origTrim.startsWith(QLatin1String("/*")) ||
            origTrim.startsWith(QLatin1String("*")) ||
            origTrim.startsWith(QLatin1String("*/"))) {
            continue;
        }

        QString line = stripComments(lines[i]).trimmed();
        if (line.isEmpty())
            continue;

        // Macro
        QRegularExpressionMatch m = macroRx.match(line);
        if (m.hasMatch()) {
            SymbolInfo s;
            s.filePath = absPath;
            s.line = i + 1;
            s.kind = QStringLiteral("macro");
            s.name = m.captured(1);
            s.snippet = lines[i].trimmed();
            s.existingComment = extractCommentBefore(lines, i);

            if (!m.captured(2).isEmpty()) {
                QStringList args = m.captured(3).split(QLatin1Char(','), QString::SkipEmptyParts);
                for (const QString &a : args) {
                    ParamInfo p;
                    p.name = a.trimmed();
                    p.type = QStringLiteral("macro argument");
                    s.params.append(p);
                }
            }

            s.signature = line;
            s.id = makeSymbolId(absPath, s.kind, s.name, s.signature);
            result.append(s);
            continue;
        }

        // class / struct / union / enum
        m = typeRx.match(line);
        if (m.hasMatch()) {
            SymbolInfo s;
            s.filePath = absPath;
            s.line = i + 1;
            s.kind = m.captured(1);
            if (!m.captured(2).isEmpty())
                s.kind += QLatin1Char(' ') + m.captured(2);

            s.name = m.captured(3);
            s.signature = line;
            s.snippet = lines[i].trimmed();
            s.existingComment = extractCommentBefore(lines, i);
            s.id = makeSymbolId(absPath, s.kind, s.name, s.signature);
            result.append(s);
            continue;
        }

        // typedef
        m = typedefRx.match(line);
        if (m.hasMatch()) {
            SymbolInfo s;
            s.filePath = absPath;
            s.line = i + 1;
            s.kind = QStringLiteral("typedef");
            s.name = m.captured(2);
            s.returnType = normalizeWs(m.captured(1));
            s.signature = line;
            s.snippet = lines[i].trimmed();
            s.existingComment = extractCommentBefore(lines, i);
            s.id = makeSymbolId(absPath, s.kind, s.name, s.signature);
            result.append(s);
            continue;
        }

        // Possible function / method
        if (looksLikeDeclaration(line)) {
            QString stmt;
            int endLine = i;

            if (buildStatement(lines, i, stmt, endLine)) {
                QString norm = normalizeWs(stmt);
                QRegularExpressionMatch fm = functionRx.match(norm);

                if (fm.hasMatch()) {
                    QString returnType = cleanReturnType(fm.captured(1));
                    QString name = fm.captured(2).trimmed();
                    QString args = fm.captured(3).trimmed();

                    if (!isControlKeyword(name)) {
                        bool hasType = !returnType.isEmpty();
                        bool methodLike = name.contains(QLatin1String("::")) ||
                                          name.startsWith(QLatin1Char('~')) ||
                                          name.startsWith(QLatin1String("operator"));

                        if (hasType || methodLike) {
                            SymbolInfo s;
                            s.filePath = absPath;
                            s.line = i + 1;
                            s.kind = QStringLiteral("function");
                            s.name = name;
                            s.returnType = returnType;
                            s.params = parseParams(args);

                            QString sig;
                            if (!returnType.isEmpty())
                                sig += returnType + QLatin1Char(' ');
                            sig += name + QLatin1Char('(') + args + QLatin1Char(')');

                            s.signature = normalizeWs(sig);
                            s.snippet = makeSnippet(lines, i, endLine);
                            s.existingComment = extractCommentBefore(lines, i);
                            s.id = makeSymbolId(absPath, s.kind, s.name, s.signature);

                            result.append(s);
                        }
                    }
                }

                if (endLine > i)
                    i = endLine;
            }
        }
    }

    return result;
}

// ============================================================
// Documentation builders
// ============================================================

static bool isUserDocEmpty(const UserDoc &d)
{
    if (!d.brief.trimmed().isEmpty())
        return false;

    if (!d.details.trimmed().isEmpty())
        return false;

    if (!d.returnDoc.trimmed().isEmpty())
        return false;

    for (auto it = d.params.constBegin(); it != d.params.constEnd(); ++it) {
        if (!it.value().trimmed().isEmpty())
            return false;
    }

    return true;
}

static QString autoBrief(const SymbolInfo &sym, const UserDoc &doc)
{
    QString b = doc.brief.trimmed();
    if (!b.isEmpty())
        return b;

    return QStringLiteral("Auto-generated documentation for %1.").arg(sym.name);
}

static QString autoDetails(const SymbolInfo &sym, const UserDoc &doc)
{
    QString d = doc.details.trimmed();
    if (!d.isEmpty())
        return d;

    return QStringLiteral("Edit this documentation in the UI and save it to SQLite or JSON.");
}

static QString makeDoxygenComment(const SymbolInfo &sym, const UserDoc &doc)
{
    QStringList out;

    QString brief = autoBrief(sym, doc);
    QString details = autoDetails(sym, doc);

    out << QStringLiteral("/**");
    out << QStringLiteral(" * @brief ") + brief;

    if (!details.isEmpty()) {
        out << QStringLiteral(" *");
        const QStringList detailLines = details.split(QLatin1Char('\n'));
        for (const QString &line : detailLines)
            out << QStringLiteral(" * ") + line;
    }

    if (sym.kind == QStringLiteral("function") || sym.kind.startsWith(QStringLiteral("macro"))) {
        for (const ParamInfo &p : sym.params) {
            if (p.name.isEmpty())
                continue;

            QString pd = doc.params.value(p.name).trimmed();
            if (pd.isEmpty())
                pd = QStringLiteral("TBD");

            out << QStringLiteral(" * @param %1 %2").arg(p.name, pd);
        }
    }

    if (sym.kind == QStringLiteral("function")) {
        QString ret = sym.returnType.trimmed();
        if (!ret.isEmpty() && ret != QLatin1String("void")) {
            QString rd = doc.returnDoc.trimmed();
            if (rd.isEmpty())
                rd = QStringLiteral("TBD");

            out << QStringLiteral(" * @return ") + rd;
        }
    }

    out << QStringLiteral(" */");
    return out.join(QLatin1Char('\n'));
}

static QString buildPreviewHtml(const SymbolInfo &sym, const UserDoc &doc)
{
    QString brief = autoBrief(sym, doc);
    QString details = autoDetails(sym, doc);

    QString html;
    html += QStringLiteral("<html><body style=\"font-family: sans-serif;\">");
    html += QStringLiteral("<h2>%1</h2>").arg(sym.name.toHtmlEscaped());
    html += QStringLiteral("<p><b>Kind:</b> %1 &nbsp;&nbsp; <b>File:</b> %2:%3</p>")
                .arg(sym.kind.toHtmlEscaped(),
                     QFileInfo(sym.filePath).fileName().toHtmlEscaped(),
                     QString::number(sym.line));

    if (!sym.returnType.isEmpty()) {
        html += QStringLiteral("<p><b>Return type:</b> %1</p>")
                    .arg(sym.returnType.toHtmlEscaped());
    }

    html += QStringLiteral("<p><b>Brief:</b> %1</p>").arg(brief.toHtmlEscaped());

    if (!details.isEmpty()) {
        QString d = details.toHtmlEscaped();
        d.replace(QLatin1String("\n"), QStringLiteral("<br>"));
        html += QStringLiteral("<p><b>Details:</b><br>%1</p>").arg(d);
    }

    if (!sym.params.isEmpty()) {
        html += QStringLiteral("<table border=\"1\" cellpadding=\"4\" cellspacing=\"0\">");
        html += QStringLiteral("<tr><th>Name</th><th>Type</th><th>Default</th><th>Description</th></tr>");

        for (const ParamInfo &p : sym.params) {
            QString desc = doc.params.value(p.name).trimmed();
            if (desc.isEmpty())
                desc = QStringLiteral("TBD");

            html += QStringLiteral("<tr><td>%1</td><td>%2</td><td>%3</td><td>%4</td></tr>")
                        .arg(p.name.toHtmlEscaped(),
                             p.type.toHtmlEscaped(),
                             p.defaultValue.toHtmlEscaped(),
                             desc.toHtmlEscaped());
        }

        html += QStringLiteral("</table>");
    }

    html += QStringLiteral("<h3>Doxygen comment</h3>");
    html += QStringLiteral("<pre>%1</pre>").arg(makeDoxygenComment(sym, doc).toHtmlEscaped());
    html += QStringLiteral("</body></html>");

    return html;
}

static QString mdEscape(const QString &s)
{
    QString t = s;
    t.replace(QLatin1String("|"), QLatin1String("\\|"));
    t.replace(QLatin1String("\n"), QLatin1String(" "));
    return t;
}

static QString buildAllMarkdown(const QList<SymbolInfo> &symbols,
                                const QHash<QString, UserDoc> &docs)
{
    QMap<QString, QList<SymbolInfo>> byFile;
    for (const SymbolInfo &s : symbols)
        byFile[s.filePath].append(s);

    QString md;
    md += QStringLiteral("# C/C++ Doxygen Documentation\n\n");
    md += QStringLiteral("Generated: %1\n\n")
              .arg(QDateTime::currentDateTime().toString(Qt::ISODate));

    for (auto it = byFile.constBegin(); it != byFile.constEnd(); ++it) {
        md += QStringLiteral("## File: `%1`\n\n").arg(it.key());

        for (const SymbolInfo &sym : it.value()) {
            UserDoc doc = docs.value(sym.id);

            QString brief = autoBrief(sym, doc);
            QString details = autoDetails(sym, doc);

            md += QStringLiteral("### %1 (%2)\n\n").arg(sym.name, sym.kind);
            md += QStringLiteral("- Line: %1\n").arg(sym.line);

            if (!sym.returnType.isEmpty())
                md += QStringLiteral("- Return type: `%1`\n").arg(sym.returnType);

            if (!sym.signature.isEmpty())
                md += QStringLiteral("- Signature: `%1`\n").arg(sym.signature);

            md += QStringLiteral("\n**Brief:** %1\n\n").arg(brief);

            if (!details.isEmpty())
                md += details.trimmed() + QStringLiteral("\n\n");

            bool hasNamedParams = false;
            for (const ParamInfo &p : sym.params) {
                if (!p.name.isEmpty()) {
                    hasNamedParams = true;
                    break;
                }
            }

            if (hasNamedParams) {
                md += QStringLiteral("| Type | Name | Default | Description |\n");
                md += QStringLiteral("|------|------|---------|-------------|\n");

                for (const ParamInfo &p : sym.params) {
                    if (p.name.isEmpty())
                        continue;

                    QString desc = doc.params.value(p.name).trimmed();
                    if (desc.isEmpty())
                        desc = QStringLiteral("TBD");

                    md += QStringLiteral("| %1 | %2 | %3 | %4 |\n")
                              .arg(mdEscape(p.type),
                                   mdEscape(p.name),
                                   mdEscape(p.defaultValue),
                                   mdEscape(desc));
                }

                md += QStringLiteral("\n");
            }

            md += QStringLiteral("<details>\n<summary>Doxygen comment</summary>\n\n");
            md += QStringLiteral("```cpp\n");
            md += makeDoxygenComment(sym, doc) + QStringLiteral("\n");
            md += QStringLiteral("```\n\n</details>\n\n");
        }
    }

    return md;
}

static QString buildAllHtml(const QList<SymbolInfo> &symbols,
                            const QHash<QString, UserDoc> &docs)
{
    QMap<QString, QList<SymbolInfo>> byFile;
    for (const SymbolInfo &s : symbols)
        byFile[s.filePath].append(s);

    QString html;
    html += QStringLiteral("<!DOCTYPE html>\n<html>\n<head>\n");
    html += QStringLiteral("<meta charset=\"utf-8\">\n");
    html += QStringLiteral("<style>\n");
    html += QStringLiteral("body { font-family: sans-serif; margin: 24px; }\n");
    html += QStringLiteral(".symbol { border: 1px solid #ddd; border-radius: 8px; padding: 12px; margin: 12px 0; }\n");
    html += QStringLiteral(".mono { font-family: monospace; background: #f6f6f6; padding: 8px; white-space: pre-wrap; }\n");
    html += QStringLiteral("table { border-collapse: collapse; margin-top: 8px; }\n");
    html += QStringLiteral("td, th { border: 1px solid #ccc; padding: 4px 8px; }\n");
    html += QStringLiteral(".meta { color: #555; font-size: 0.9em; margin-bottom: 8px; }\n");
    html += QStringLiteral("</style>\n");
    html += QStringLiteral("</head>\n<body>\n");

    html += QStringLiteral("<h1>C/C++ Doxygen Documentation</h1>\n");
    html += QStringLiteral("<p>Generated: %1</p>\n")
                .arg(QDateTime::currentDateTime().toString(Qt::ISODate).toHtmlEscaped());

    for (auto it = byFile.constBegin(); it != byFile.constEnd(); ++it) {
        html += QStringLiteral("<h2>File: %1</h2>\n").arg(it.key().toHtmlEscaped());

        for (const SymbolInfo &sym : it.value()) {
            UserDoc doc = docs.value(sym.id);

            QString brief = autoBrief(sym, doc);
            QString details = autoDetails(sym, doc);

            html += QStringLiteral("<div class=\"symbol\">\n");
            html += QStringLiteral("<h3>%1 <small>(%2)</small></h3>\n")
                        .arg(sym.name.toHtmlEscaped(), sym.kind.toHtmlEscaped());

            html += QStringLiteral("<div class=\"meta\">Line %1</div>\n")
                        .arg(sym.line);

            if (!sym.returnType.isEmpty()) {
                html += QStringLiteral("<p><b>Return type:</b> %1</p>\n")
                            .arg(sym.returnType.toHtmlEscaped());
            }

            html += QStringLiteral("<p><b>Brief:</b> %1</p>\n").arg(brief.toHtmlEscaped());

            if (!details.isEmpty()) {
                QString d = details.toHtmlEscaped();
                d.replace(QLatin1String("\n"), QStringLiteral("<br>"));
                html += QStringLiteral("<p><b>Details:</b><br>%1</p>\n").arg(d);
            }

            bool hasNamedParams = false;
            for (const ParamInfo &p : sym.params) {
                if (!p.name.isEmpty()) {
                    hasNamedParams = true;
                    break;
                }
            }

            if (hasNamedParams) {
                html += QStringLiteral("<table>\n");
                html += QStringLiteral("<tr><th>Name</th><th>Type</th><th>Default</th><th>Description</th></tr>\n");

                for (const ParamInfo &p : sym.params) {
                    if (p.name.isEmpty())
                        continue;

                    QString desc = doc.params.value(p.name).trimmed();
                    if (desc.isEmpty())
                        desc = QStringLiteral("TBD");

                    html += QStringLiteral("<tr><td>%1</td><td>%2</td><td>%3</td><td>%4</td></tr>\n")
                                .arg(p.name.toHtmlEscaped(),
                                     p.type.toHtmlEscaped(),
                                     p.defaultValue.toHtmlEscaped(),
                                     desc.toHtmlEscaped());
                }

                html += QStringLiteral("</table>\n");
            }

            html += QStringLiteral("<div class=\"mono\">%1</div>\n")
                        .arg(makeDoxygenComment(sym, doc).toHtmlEscaped());

            html += QStringLiteral("</div>\n");
        }
    }

    html += QStringLiteral("</body>\n</html>\n");
    return html;
}

// ============================================================
// SQLite persistence
// ============================================================

static QSqlDatabase openDb(const QString &path, QString &err)
{
    const QString connName = QStringLiteral("cpp_doxygen_db");

    QFileInfo fi(path);
    if (!fi.absoluteDir().exists())
        QDir().mkpath(fi.absoluteDir().absolutePath());

    QSqlDatabase db;

    if (QSqlDatabase::contains(connName))
        db = QSqlDatabase::database(connName);
    else
        db = QSqlDatabase::addDatabase(QStringLiteral("QSQLITE"), connName);

    if (!db.isValid()) {
        err = QStringLiteral("SQLite database driver is not available.");
        return db;
    }

    if (db.isOpen()) {
        if (db.databaseName() != path) {
            db.close();
            db.setDatabaseName(path);
        }
    } else {
        db.setDatabaseName(path);
    }

    if (!db.isOpen()) {
        if (!db.open()) {
            err = db.lastError().text();
            return db;
        }
    }

    QSqlQuery q(db);
    if (!q.exec(QStringLiteral(
            "CREATE TABLE IF NOT EXISTS cpp_docs ("
            "symbol_id TEXT PRIMARY KEY,"
            "file TEXT,"
            "kind TEXT,"
            "name TEXT,"
            "signature TEXT,"
            "brief TEXT,"
            "details TEXT,"
            "return_doc TEXT,"
            "params TEXT,"
            "updated TEXT)"))) {
        err = q.lastError().text();
    }

    return db;
}

static bool saveDocsToDb(const QString &path,
                         const QList<SymbolInfo> &symbols,
                         const QHash<QString, UserDoc> &docs,
                         QString &err)
{
    QSqlDatabase db = openDb(path, err);
    if (!db.isOpen())
        return false;

    for (const SymbolInfo &s : symbols) {
        if (!docs.contains(s.id))
            continue;

        UserDoc d = docs.value(s.id);

        if (isUserDocEmpty(d)) {
            QSqlQuery del(db);
            del.prepare(QStringLiteral("DELETE FROM cpp_docs WHERE symbol_id = ?"));
            del.addBindValue(s.id);
            if (!del.exec()) {
                err = del.lastError().text();
                return false;
            }
            continue;
        }

        QJsonObject paramsObj;
        for (auto it = d.params.constBegin(); it != d.params.constEnd(); ++it) {
            if (!it.value().trimmed().isEmpty())
                paramsObj.insert(it.key(), it.value());
        }

        QJsonDocument paramsDoc(paramsObj);

        QSqlQuery q(db);
        q.prepare(QStringLiteral(
            "INSERT OR REPLACE INTO cpp_docs "
            "(symbol_id, file, kind, name, signature, brief, details, return_doc, params, updated) "
            "VALUES (?,?,?,?,?,?,?,?,?,?)"));

        q.addBindValue(s.id);
        q.addBindValue(s.filePath);
        q.addBindValue(s.kind);
        q.addBindValue(s.name);
        q.addBindValue(s.signature);
        q.addBindValue(d.brief);
        q.addBindValue(d.details);
        q.addBindValue(d.returnDoc);
        q.addBindValue(QString::fromUtf8(paramsDoc.toJson(QJsonDocument::Compact)));
        q.addBindValue(QDateTime::currentDateTime().toString(Qt::ISODate));

        if (!q.exec()) {
            err = q.lastError().text();
            return false;
        }
    }

    err.clear();
    return true;
}

static bool loadDocsFromDb(const QString &path,
                           QHash<QString, UserDoc> &docs,
                           QString &err)
{
    QSqlDatabase db = openDb(path, err);
    if (!db.isOpen())
        return false;

    QSqlQuery q(db);
    if (!q.exec(QStringLiteral(
            "SELECT symbol_id, brief, details, return_doc, params FROM cpp_docs"))) {
        err = q.lastError().text();
        return false;
    }

    docs.clear();

    while (q.next()) {
        UserDoc d;
        QString id = q.value(0).toString();
        d.brief = q.value(1).toString();
        d.details = q.value(2).toString();
        d.returnDoc = q.value(3).toString();

        QByteArray paramsBa = q.value(4).toString().toUtf8();
        QJsonParseError pe;
        QJsonDocument paramsDoc = QJsonDocument::fromJson(paramsBa, &pe);

        if (pe.error == QJsonParseError::NoError && paramsDoc.isObject()) {
            QJsonObject paramsObj = paramsDoc.object();
            for (auto it = paramsObj.constBegin(); it != paramsObj.constEnd(); ++it)
                d.params.insert(it.key(), it.value().toString());
        }

        docs.insert(id, d);
    }

    err.clear();
    return true;
}

// ============================================================
// JSON persistence
// ============================================================

static bool exportDocsJson(const QString &path,
                           const QList<SymbolInfo> &symbols,
                           const QHash<QString, UserDoc> &docs,
                           QString &err)
{
    QJsonArray arr;

    for (const SymbolInfo &s : symbols) {
        if (!docs.contains(s.id))
            continue;

        UserDoc d = docs.value(s.id);
        if (isUserDocEmpty(d))
            continue;

        QJsonObject paramsObj;
        for (auto it = d.params.constBegin(); it != d.params.constEnd(); ++it) {
            if (!it.value().trimmed().isEmpty())
                paramsObj.insert(it.key(), it.value());
        }

        QJsonObject o;
        o.insert(QStringLiteral("symbol_id"), s.id);
        o.insert(QStringLiteral("file"), s.filePath);
        o.insert(QStringLiteral("kind"), s.kind);
        o.insert(QStringLiteral("name"), s.name);
        o.insert(QStringLiteral("signature"), s.signature);
        o.insert(QStringLiteral("brief"), d.brief);
        o.insert(QStringLiteral("details"), d.details);
        o.insert(QStringLiteral("return_doc"), d.returnDoc);
        o.insert(QStringLiteral("params"), paramsObj);

        arr.append(o);
    }

    QJsonObject root;
    root.insert(QStringLiteral("version"), 1);
    root.insert(QStringLiteral("generated"),
                QDateTime::currentDateTime().toString(Qt::ISODate));
    root.insert(QStringLiteral("docs"), arr);

    QJsonDocument doc(root);

    QFile f(path);
    if (!f.open(QIODevice::WriteOnly | QIODevice::Text)) {
        err = f.errorString();
        return false;
    }

    if (f.write(doc.toJson(QJsonDocument::Indented)) < 0) {
        err = f.errorString();
        return false;
    }

    err.clear();
    return true;
}

static bool importDocsJson(const QString &path,
                           QHash<QString, UserDoc> &docs,
                           QString &err)
{
    QFile f(path);
    if (!f.open(QIODevice::ReadOnly | QIODevice::Text)) {
        err = f.errorString();
        return false;
    }

    QJsonParseError pe;
    QJsonDocument doc = QJsonDocument::fromJson(f.readAll(), &pe);

    if (pe.error != QJsonParseError::NoError) {
        err = pe.errorString();
        return false;
    }

    QJsonArray arr;

    if (doc.isObject()) {
        arr = doc.object().value(QStringLiteral("docs")).toArray();
    } else if (doc.isArray()) {
        arr = doc.array();
    } else {
        err = QStringLiteral("Unexpected JSON format.");
        return false;
    }

    docs.clear();

    for (const QJsonValue &v : arr) {
        QJsonObject o = v.toObject();

        UserDoc d;
        d.brief = o.value(QStringLiteral("brief")).toString();
        d.details = o.value(QStringLiteral("details")).toString();
        d.returnDoc = o.value(QStringLiteral("return_doc")).toString();

        QJsonObject paramsObj = o.value(QStringLiteral("params")).toObject();
        for (auto it = paramsObj.constBegin(); it != paramsObj.constEnd(); ++it)
            d.params.insert(it.key(), it.value().toString());

        docs.insert(o.value(QStringLiteral("symbol_id")).toString(), d);
    }

    err.clear();
    return true;
}

// ============================================================
// Main window
// ============================================================

class MainWindow : public QMainWindow
{
public:
    explicit MainWindow(QWidget *parent = nullptr);

private:
    void setupUi();

    void openFile();
    void scanDirectory();
    void parseAndAddFile(const QString &path);
    void refreshTree();

    void saveCurrentEditor();
    void loadEditorForSymbol(const QString &id);
    void updateGeneratedForCurrent();
    void updateSourceTabForCurrent();

    void saveDb();
    void loadDb();
    void exportJson();
    void importJson();
    void exportMarkdown();
    void exportHtml();
    void generateCommentedSource();

private:
    QTreeWidget *tree = nullptr;
    QLineEdit *dbPathEdit = nullptr;

    QLineEdit *briefEdit = nullptr;
    QLineEdit *returnEdit = nullptr;
    QPlainTextEdit *detailsEdit = nullptr;
    QTreeWidget *paramTree = nullptr;

    QPlainTextEdit *generatedEdit = nullptr;
    QTextBrowser *previewBrowser = nullptr;
    QPlainTextEdit *sourceEdit = nullptr;

    QList<SymbolInfo> symbols;
    QHash<QString, SymbolInfo> symbolsById;
    QHash<QString, UserDoc> userDocs;

    QString currentSymbolId;
    bool loadingEditors = false;
    QString lastDir;
};

MainWindow::MainWindow(QWidget *parent)
    : QMainWindow(parent)
{
    lastDir = QDir::homePath();
    setWindowTitle(QStringLiteral("Qt 5.12 C/C++ Doxygen Comment Generator"));
    resize(1350, 850);
    setupUi();
}

void MainWindow::setupUi()
{
    // ------------------------------------------------------------
    // Actions
    // ------------------------------------------------------------

    QAction *actOpen = new QAction(QStringLiteral("Open File"), this);
    QAction *actScanDir = new QAction(QStringLiteral("Scan Directory"), this);

    QAction *actSaveDb = new QAction(QStringLiteral("Save DB"), this);
    QAction *actLoadDb = new QAction(QStringLiteral("Load DB"), this);

    QAction *actExportJson = new QAction(QStringLiteral("Export JSON"), this);
    QAction *actImportJson = new QAction(QStringLiteral("Import JSON"), this);

    QAction *actExportMd = new QAction(QStringLiteral("Export Markdown"), this);
    QAction *actExportHtml = new QAction(QStringLiteral("Export HTML"), this);
    QAction *actCommentedSource = new QAction(QStringLiteral("Generate Commented Source"), this);

    QAction *actBrowseDb = new QAction(QStringLiteral("Browse"), this);
    QAction *actExit = new QAction(QStringLiteral("Exit"), this);

    connect(actOpen, &QAction::triggered, this, [this]() {
        openFile();
    });

    connect(actScanDir, &QAction::triggered, this, [this]() {
        scanDirectory();
    });

    connect(actSaveDb, &QAction::triggered, this, [this]() {
        saveDb();
    });

    connect(actLoadDb, &QAction::triggered, this, [this]() {
        loadDb();
    });

    connect(actExportJson, &QAction::triggered, this, [this]() {
        exportJson();
    });

    connect(actImportJson, &QAction::triggered, this, [this]() {
        importJson();
    });

    connect(actExportMd, &QAction::triggered, this, [this]() {
        exportMarkdown();
    });

    connect(actExportHtml, &QAction::triggered, this, [this]() {
        exportHtml();
    });

    connect(actCommentedSource, &QAction::triggered, this, [this]() {
        generateCommentedSource();
    });

    connect(actBrowseDb, &QAction::triggered, this, [this]() {
        QString file = QFileDialog::getSaveFileName(
            this,
            QStringLiteral("Choose Documentation Database"),
            dbPathEdit->text(),
            QStringLiteral("SQLite (*.sqlite *.db);;All Files (*)"));

        if (!file.isEmpty())
            dbPathEdit->setText(file);
    });

    connect(actExit, &QAction::triggered, this, &QWidget::close);

    // ------------------------------------------------------------
    // Menu
    // ------------------------------------------------------------

    QMenu *fileMenu = menuBar()->addMenu(QStringLiteral("&File"));
    fileMenu->addAction(actOpen);
    fileMenu->addAction(actScanDir);
    fileMenu->addSeparator();
    fileMenu->addAction(actExit);

    QMenu *docsMenu = menuBar()->addMenu(QStringLiteral("&Docs"));
    docsMenu->addAction(actSaveDb);
    docsMenu->addAction(actLoadDb);
    docsMenu->addSeparator();
    docsMenu->addAction(actExportJson);
    docsMenu->addAction(actImportJson);
    docsMenu->addSeparator();
    docsMenu->addAction(actExportMd);
    docsMenu->addAction(actExportHtml);
    docsMenu->addSeparator();
    docsMenu->addAction(actCommentedSource);

    // ------------------------------------------------------------
    // Toolbar
    // ------------------------------------------------------------

    QToolBar *tb = addToolBar(QStringLiteral("Main"));
    tb->setMovable(false);

    tb->addAction(actOpen);
    tb->addAction(actScanDir);
    tb->addSeparator();

    tb->addAction(actSaveDb);
    tb->addAction(actLoadDb);
    tb->addSeparator();

    tb->addAction(actExportJson);
    tb->addAction(actImportJson);
    tb->addSeparator();

    tb->addAction(actExportMd);
    tb->addAction(actExportHtml);
    tb->addSeparator();

    tb->addAction(actCommentedSource);
    tb->addSeparator();

    tb->addWidget(new QLabel(QStringLiteral(" DB: "), tb));

    dbPathEdit = new QLineEdit(tb);
    dbPathEdit->setText(QDir::currentPath() + QStringLiteral("/cpp_doxygen_docs.sqlite"));
    dbPathEdit->setMinimumWidth(280);
    tb->addWidget(dbPathEdit);

    tb->addAction(actBrowseDb);

    // ------------------------------------------------------------
    // Tree
    // ------------------------------------------------------------

    tree = new QTreeWidget;
    tree->setHeaderLabels({
        QStringLiteral("Name"),
        QStringLiteral("Kind"),
        QStringLiteral("Return"),
        QStringLiteral("Line")
    });
    tree->setAlternatingRowColors(true);
    tree->setSelectionBehavior(QAbstractItemView::SelectRows);
    tree->setEditTriggers(QAbstractItemView::NoEditTriggers);
    tree->setMinimumWidth(420);

    tree->header()->setSectionResizeMode(0, QHeaderView::Stretch);
    tree->header()->setSectionResizeMode(1, QHeaderView::ResizeToContents);
    tree->header()->setSectionResizeMode(2, QHeaderView::ResizeToContents);
    tree->header()->setSectionResizeMode(3, QHeaderView::ResizeToContents);

    // ------------------------------------------------------------
    // Right side editor form
    // ------------------------------------------------------------

    briefEdit = new QLineEdit;
    briefEdit->setPlaceholderText(QStringLiteral("Brief description"));

    returnEdit = new QLineEdit;
    returnEdit->setPlaceholderText(QStringLiteral("Return description"));

    detailsEdit = new QPlainTextEdit;
    detailsEdit->setPlaceholderText(QStringLiteral("Detailed description"));
    detailsEdit->setMinimumHeight(90);

    paramTree = new QTreeWidget;
    paramTree->setHeaderLabels({
        QStringLiteral("Parameter"),
        QStringLiteral("Type"),
        QStringLiteral("Documentation")
    });
    paramTree->setRootIsDecorated(false);
    paramTree->setMinimumHeight(130);
    paramTree->setColumnWidth(0, 160);
    paramTree->setColumnWidth(1, 220);

    QVBoxLayout *formLayout = new QVBoxLayout;
    formLayout->addWidget(new QLabel(QStringLiteral("Brief")));
    formLayout->addWidget(briefEdit);
    formLayout->addWidget(new QLabel(QStringLiteral("Return")));
    formLayout->addWidget(returnEdit);
    formLayout->addWidget(new QLabel(QStringLiteral("Details")));
    formLayout->addWidget(detailsEdit);
    formLayout->addWidget(new QLabel(QStringLiteral("Parameters")));
    formLayout->addWidget(paramTree);
    formLayout->addStretch();

    QWidget *formWidget = new QWidget;
    formWidget->setLayout(formLayout);

    QScrollArea *scroll = new QScrollArea;
    scroll->setWidget(formWidget);
    scroll->setWidgetResizable(true);

    // ------------------------------------------------------------
    // Bottom tabs
    // ------------------------------------------------------------

    generatedEdit = new QPlainTextEdit;
    generatedEdit->setReadOnly(true);
    generatedEdit->setLineWrapMode(QPlainTextEdit::NoWrap);

    previewBrowser = new QTextBrowser;
    previewBrowser->setOpenExternalLinks(false);

    sourceEdit = new QPlainTextEdit;
    sourceEdit->setReadOnly(true);

    QTabWidget *tabs = new QTabWidget;
    tabs->addTab(generatedEdit, QStringLiteral("Generated Comment"));
    tabs->addTab(previewBrowser, QStringLiteral("Preview"));
    tabs->addTab(sourceEdit, QStringLiteral("Source Info"));

    QSplitter *rightSplit = new QSplitter(Qt::Vertical);
    rightSplit->addWidget(scroll);
    rightSplit->addWidget(tabs);
    rightSplit->setStretchFactor(0, 1);
    rightSplit->setStretchFactor(1, 1);

    QSplitter *mainSplit = new QSplitter(Qt::Horizontal);
    mainSplit->addWidget(tree);
    mainSplit->addWidget(rightSplit);
    mainSplit->setStretchFactor(0, 1);
    mainSplit->setStretchFactor(1, 2);

    setCentralWidget(mainSplit);

    // ------------------------------------------------------------
    // Signals
    // ------------------------------------------------------------

    connect(tree, &QTreeWidget::currentItemChanged, this,
            [this](QTreeWidgetItem *current, QTreeWidgetItem *previous) {
        Q_UNUSED(previous);

        saveCurrentEditor();

        if (!current) {
            loadEditorForSymbol(QString());
            return;
        }

        QString id = current->data(0, Qt::UserRole).toString();
        loadEditorForSymbol(id);
    });

    connect(briefEdit, &QLineEdit::textChanged, this, [this]() {
        if (!loadingEditors)
            saveCurrentEditor();
    });

    connect(returnEdit, &QLineEdit::textChanged, this, [this]() {
        if (!loadingEditors)
            saveCurrentEditor();
    });

    connect(detailsEdit, &QPlainTextEdit::textChanged, this, [this]() {
        if (!loadingEditors)
            saveCurrentEditor();
    });
}

void MainWindow::openFile()
{
    QString file = QFileDialog::getOpenFileName(
        this,
        QStringLiteral("Open C/C++ File"),
        lastDir,
        QStringLiteral("C/C++ Files (*.c *.cpp *.cxx *.cc *.h *.hpp *.hxx *.hh *.inl);;All Files (*)"));

    if (file.isEmpty())
        return;

    lastDir = QFileInfo(file).absolutePath();

    symbols.clear();
    symbolsById.clear();
    userDocs.clear();
    currentSymbolId.clear();

    parseAndAddFile(file);
    refreshTree();

    statusBar()->showMessage(
        QStringLiteral("Parsed %1 symbols from %2")
            .arg(symbols.size())
            .arg(QFileInfo(file).fileName()),
        5000);
}

void MainWindow::scanDirectory()
{
    QString dir = QFileDialog::getExistingDirectory(
        this,
        QStringLiteral("Scan Directory"),
        lastDir);

    if (dir.isEmpty())
        return;

    lastDir = dir;

    symbols.clear();
    symbolsById.clear();
    userDocs.clear();
    currentSymbolId.clear();

    QStringList filters;
    filters << QStringLiteral("*.c")
            << QStringLiteral("*.cpp")
            << QStringLiteral("*.cxx")
            << QStringLiteral("*.cc")
            << QStringLiteral("*.h")
            << QStringLiteral("*.hpp")
            << QStringLiteral("*.hxx")
            << QStringLiteral("*.hh")
            << QStringLiteral("*.inl");

    QDirIterator it(dir, filters, QDir::Files, QDirIterator::Subdirectories);

    while (it.hasNext())
        parseAndAddFile(it.next());

    refreshTree();

    statusBar()->showMessage(
        QStringLiteral("Parsed %1 symbols from directory.").arg(symbols.size()),
        5000);
}

void MainWindow::parseAndAddFile(const QString &path)
{
    QString err;
    QList<SymbolInfo> parsed = parseCppFile(path, &err);

    for (const SymbolInfo &s : parsed) {
        if (!symbolsById.contains(s.id)) {
            symbols.append(s);
            symbolsById.insert(s.id, s);
        }
    }

    if (!err.isEmpty())
        statusBar()->showMessage(err, 5000);
}

void MainWindow::refreshTree()
{
    tree->clear();

    QList<SymbolInfo> sorted = symbols;

    std::sort(sorted.begin(), sorted.end(),
              [](const SymbolInfo &a, const SymbolInfo &b) {
        if (a.filePath != b.filePath)
            return a.filePath < b.filePath;
        return a.line < b.line;
    });

    QMap<QString, QTreeWidgetItem*> fileItems;

    for (const SymbolInfo &s : sorted) {
        if (!fileItems.contains(s.filePath)) {
            QTreeWidgetItem *top = new QTreeWidgetItem;
            top->setText(0, QDir::toNativeSeparators(s.filePath));
            top->setText(1, QStringLiteral("file"));
            top->setData(0, Qt::UserRole + 1, s.filePath);
            tree->addTopLevelItem(top);
            fileItems.insert(s.filePath, top);
        }

        QTreeWidgetItem *item = new QTreeWidgetItem;
        item->setText(0, s.name);
        item->setText(1, s.kind);
        item->setText(2, s.returnType);
        item->setText(3, QString::number(s.line));
        item->setData(0, Qt::UserRole, s.id);

        fileItems.value(s.filePath)->addChild(item);
    }

    tree->expandAll();
}

void MainWindow::saveCurrentEditor()
{
    if (currentSymbolId.isEmpty() || loadingEditors)
        return;

    if (!symbolsById.contains(currentSymbolId))
        return;

    UserDoc doc;
    doc.brief = briefEdit->text();
    doc.returnDoc = returnEdit->text();
    doc.details = detailsEdit->toPlainText();

    for (int i = 0; i < paramTree->topLevelItemCount(); ++i) {
        QTreeWidgetItem *item = paramTree->topLevelItem(i);
        QString name = item->data(0, Qt::UserRole).toString();

        QLineEdit *edit = qobject_cast<QLineEdit*>(paramTree->itemWidget(item, 2));
        if (edit && !name.isEmpty())
            doc.params.insert(name, edit->text());
    }

    userDocs.insert(currentSymbolId, doc);
    updateGeneratedForCurrent();
}

void MainWindow::loadEditorForSymbol(const QString &id)
{
    currentSymbolId = id;
    loadingEditors = true;

    briefEdit->clear();
    returnEdit->clear();
    detailsEdit->clear();
    paramTree->clear();
    generatedEdit->clear();
    previewBrowser->clear();
    sourceEdit->clear();

    if (!id.isEmpty() && symbolsById.contains(id)) {
        SymbolInfo sym = symbolsById.value(id);
        UserDoc doc = userDocs.value(id);

        briefEdit->setText(doc.brief);
        returnEdit->setText(doc.returnDoc);
        detailsEdit->setPlainText(doc.details);

        for (const ParamInfo &p : sym.params) {
            if (p.name.isEmpty())
                continue;

            QTreeWidgetItem *item = new QTreeWidgetItem(paramTree);
            item->setText(0, p.name);
            item->setText(1, p.type);
            item->setData(0, Qt::UserRole, p.name);
            item->setFlags(Qt::ItemIsEnabled | Qt::ItemIsSelectable);

            QLineEdit *edit = new QLineEdit;
            edit->setText(doc.params.value(p.name));
            edit->setPlaceholderText(QStringLiteral("Parameter description"));

            paramTree->setItemWidget(item, 2, edit);

            connect(edit, &QLineEdit::textChanged, this, [this]() {
                if (!loadingEditors)
                    saveCurrentEditor();
            });
        }
    }

    loadingEditors = false;

    updateGeneratedForCurrent();
    updateSourceTabForCurrent();
}

void MainWindow::updateGeneratedForCurrent()
{
    if (currentSymbolId.isEmpty() || !symbolsById.contains(currentSymbolId)) {
        generatedEdit->clear();
        previewBrowser->clear();
        return;
    }

    SymbolInfo sym = symbolsById.value(currentSymbolId);
    UserDoc doc = userDocs.value(currentSymbolId);

    bool retEnabled = (sym.kind == QStringLiteral("function") &&
                       !sym.returnType.trimmed().isEmpty() &&
                       sym.returnType.trimmed() != QLatin1String("void"));

    returnEdit->setEnabled(retEnabled);

    generatedEdit->setPlainText(makeDoxygenComment(sym, doc));
    previewBrowser->setHtml(buildPreviewHtml(sym, doc));
}

void MainWindow::updateSourceTabForCurrent()
{
    if (currentSymbolId.isEmpty() || !symbolsById.contains(currentSymbolId)) {
        sourceEdit->clear();
        return;
    }

    SymbolInfo sym = symbolsById.value(currentSymbolId);

    QStringList info;
    info << QStringLiteral("Kind: %1").arg(sym.kind);
    info << QStringLiteral("Name: %1").arg(sym.name);
    info << QStringLiteral("File: %1").arg(sym.filePath);
    info << QStringLiteral("Line: %1").arg(sym.line);
    info << QStringLiteral("Return type: %1").arg(sym.returnType);
    info << QStringLiteral("Signature: %1").arg(sym.signature);
    info << QString();
    info << QStringLiteral("Existing comment:");
    info << sym.existingComment;
    info << QString();
    info << QStringLiteral("Snippet:");
    info << sym.snippet;

    sourceEdit->setPlainText(info.join(QLatin1Char('\n')));
}

void MainWindow::saveDb()
{
    if (symbols.isEmpty()) {
        statusBar()->showMessage(QStringLiteral("No symbols parsed."), 5000);
        return;
    }

    QString err;
    QString dbPath = dbPathEdit->text().trimmed();

    if (saveDocsToDb(dbPath, symbols, userDocs, err)) {
        statusBar()->showMessage(
            QStringLiteral("Saved documentation edits to %1").arg(dbPath),
            5000);
    } else {
        QMessageBox::warning(this, QStringLiteral("Database Error"), err);
    }
}

void MainWindow::loadDb()
{
    QString err;
    QString dbPath = dbPathEdit->text().trimmed();

    QHash<QString, UserDoc> loaded;
    if (!loadDocsFromDb(dbPath, loaded, err)) {
        QMessageBox::warning(this, QStringLiteral("Database Error"), err);
        return;
    }

    userDocs = loaded;

    if (!currentSymbolId.isEmpty())
        loadEditorForSymbol(currentSymbolId);

    statusBar()->showMessage(
        QStringLiteral("Loaded documentation edits from %1").arg(dbPath),
        5000);
}

void MainWindow::exportJson()
{
    QString defaultName = QDir::currentPath() + QStringLiteral("/cpp_doxygen_docs.json");

    QString file = QFileDialog::getSaveFileName(
        this,
        QStringLiteral("Export JSON Documentation"),
        defaultName,
        QStringLiteral("JSON (*.json);;All Files (*)"));

    if (file.isEmpty())
        return;

    QString err;
    if (exportDocsJson(file, symbols, userDocs, err)) {
        statusBar()->showMessage(
            QStringLiteral("Exported JSON to %1").arg(file),
            5000);
    } else {
        QMessageBox::warning(this, QStringLiteral("Export Error"), err);
    }
}

void MainWindow::importJson()
{
    QString file = QFileDialog::getOpenFileName(
        this,
        QStringLiteral("Import JSON Documentation"),
        lastDir,
        QStringLiteral("JSON (*.json);;All Files (*)"));

    if (file.isEmpty())
        return;

    QString err;
    QHash<QString, UserDoc> loaded;

    if (!importDocsJson(file, loaded, err)) {
        QMessageBox::warning(this, QStringLiteral("Import Error"), err);
        return;
    }

    userDocs = loaded;

    if (!currentSymbolId.isEmpty())
        loadEditorForSymbol(currentSymbolId);

    statusBar()->showMessage(
        QStringLiteral("Imported JSON documentation from %1").arg(file),
        5000);
}

void MainWindow::exportMarkdown()
{
    if (symbols.isEmpty()) {
        statusBar()->showMessage(QStringLiteral("No symbols parsed."), 5000);
        return;
    }

    QString file = QFileDialog::getSaveFileName(
        this,
        QStringLiteral("Export Markdown"),
        QDir::currentPath() + QStringLiteral("/documentation.md"),
        QStringLiteral("Markdown (*.md);;All Files (*)"));

    if (file.isEmpty())
        return;

    QFile f(file);
    if (!f.open(QIODevice::WriteOnly | QIODevice::Text)) {
        QMessageBox::warning(this, QStringLiteral("Export Error"), f.errorString());
        return;
    }

    QString md = buildAllMarkdown(symbols, userDocs);
    f.write(md.toUtf8());

    statusBar()->showMessage(
        QStringLiteral("Exported Markdown to %1").arg(file),
        5000);
}

void MainWindow::exportHtml()
{
    if (symbols.isEmpty()) {
        statusBar()->showMessage(QStringLiteral("No symbols parsed."), 5000);
        return;
    }

    QString file = QFileDialog::getSaveFileName(
        this,
        QStringLiteral("Export HTML"),
        QDir::currentPath() + QStringLiteral("/documentation.html"),
        QStringLiteral("HTML (*.html *.htm);;All Files (*)"));

    if (file.isEmpty())
        return;

    QFile f(file);
    if (!f.open(QIODevice::WriteOnly | QIODevice::Text)) {
        QMessageBox::warning(this, QStringLiteral("Export Error"), f.errorString());
        return;
    }

    QString html = buildAllHtml(symbols, userDocs);
    f.write(html.toUtf8());

    statusBar()->showMessage(
        QStringLiteral("Exported HTML to %1").arg(file),
        5000);
}

static QString leadingWhitespace(const QString &line)
{
    int i = 0;
    while (i < line.size() &&
           (line[i] == QLatin1Char(' ') || line[i] == QLatin1Char('\t'))) {
        ++i;
    }

    return line.left(i);
}

void MainWindow::generateCommentedSource()
{
    QTreeWidgetItem *cur = tree->currentItem();
    QString file;

    if (cur) {
        QString id = cur->data(0, Qt::UserRole).toString();
        if (!id.isEmpty() && symbolsById.contains(id)) {
            file = symbolsById.value(id).filePath;
        } else {
            file = cur->data(0, Qt::UserRole + 1).toString();
        }
    }

    if (file.isEmpty() && !symbols.isEmpty())
        file = symbols.first().filePath;

    if (file.isEmpty()) {
        QMessageBox::information(
            this,
            QStringLiteral("No File"),
            QStringLiteral("No parsed file selected."));
        return;
    }

    QFile in(file);
    if (!in.open(QIODevice::ReadOnly | QIODevice::Text)) {
        QMessageBox::warning(this, QStringLiteral("Read Error"), in.errorString());
        return;
    }

    QStringList lines = QString::fromUtf8(in.readAll()).split(QLatin1Char('\n'));

    QFileInfo fi(file);
    QString suffix = fi.suffix();
    QString defaultOut = fi.dir().filePath(
        fi.completeBaseName() + QStringLiteral("_doxygen") +
        (suffix.isEmpty() ? QString() : QStringLiteral(".") + suffix));

    QString outPath = QFileDialog::getSaveFileName(
        this,
        QStringLiteral("Save Commented Source"),
        defaultOut,
        QStringLiteral("C/C++ Files (*.c *.cpp *.cxx *.cc *.h *.hpp *.hxx *.hh *.inl);;All Files (*)"));

    if (outPath.isEmpty())
        return;

    QMultiMap<int, QString> inserts;

    for (const SymbolInfo &s : symbols) {
        if (s.filePath != file)
            continue;

        if (!s.existingComment.trimmed().isEmpty())
            continue;

        inserts.insert(s.line, makeDoxygenComment(s, userDocs.value(s.id)));
    }

    if (inserts.isEmpty()) {
        QMessageBox::information(
            this,
            QStringLiteral("Nothing To Insert"),
            QStringLiteral("No missing documentation comments were found for this file."));
        return;
    }

    QStringList outLines;

    for (int ln = 1; ln <= lines.size(); ++ln) {
        if (inserts.contains(ln)) {
            QString indent = leadingWhitespace(lines.at(ln - 1));
            const QList<QString> comments = inserts.values(ln);

            for (const QString &comment : comments) {
                const QStringList commentLines = comment.split(QLatin1Char('\n'));
                for (const QString &cline : commentLines)
                    outLines << indent + cline;
            }
        }

        outLines << lines.at(ln - 1);
    }

    QFile out(outPath);
    if (!out.open(QIODevice::WriteOnly | QIODevice::Text)) {
        QMessageBox::warning(this, QStringLiteral("Write Error"), out.errorString());
        return;
    }

    out.write(outLines.join(QStringLiteral("\n")).toUtf8());

    statusBar()->showMessage(
        QStringLiteral("Generated commented source: %1").arg(outPath),
        5000);
}

// ============================================================
// main
// ============================================================

int main(int argc, char *argv[])
{
    QApplication app(argc, argv);
    app.setApplicationName(QStringLiteral("Qt C/C++ Doxygen Comment Generator"));

    MainWindow w;
    w.show();

    return app.exec();
}
