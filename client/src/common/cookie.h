#pragma once
#include <string>
inline std::string cookie_header(const std::string& cookie) {
    return std::string(".ROBLOSECURITY=") + cookie;
}
