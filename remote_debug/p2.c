// RVT succeed in proving this equivalence with CS_PART_EQ rule

int f(int n) {
    int x;
    if (n <= 0) return 0;
    if (n <= 2) return 1;
    x = n;
    if (x > 5 && x < 8)
        return f(n - 3) + f(n - 2) + f(n - 2);
    else
        return f(n - 1) + f(n - 2);
}

int main() {
    int n;
    return f(n);
}