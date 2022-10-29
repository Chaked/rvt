int f(int n) {
    if (n <= 0) return 0;
    if (n == 1) return 1;
    return f(n - 1) + f(n - 2);
}

int main() {
    int n;
    return f(n);
}/*int fact(int n) {
        if (n <= 1) return 1;
        if (n == 2) return 2;
        if (n == 3) return 6;
        return n * (n - 1) * fact(n - 2);
}

int main() {
    int n;
    return fact(n);
}

int f(int n) {
    if (n <= 0) return 0;
    if (n <= 2) return 1;
    return f(n - 3) + f(n - 2) + f(n - 2);
}

int main() {
    int n;
    return f(n);
}



*/