char fact(char n) {
        if (n <= 1) return 1;
        if (n == 2) return 2;
        if (n == 3) return 6;
        return n * (n - 1) * fact(n - 2);
}

char main() {
    char n;
    return fact(n);
}