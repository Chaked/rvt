int fact1(int m) {
    if (m <= 1) return 1;
    return m * fact1(m - 1);
}

int main() {
    int n;
    return fact1(n);
}