QT += core gui widgets sql

greaterThan(QT_MAJOR_VERSION, 4): QT += widgets

CONFIG += c++11
TARGET = DoxygenGenerator
TEMPLATE = app

SOURCES += main.cpp