// Equal
/* RVT fails to prove it because the SAT solver times out due to the modulo
    operator.
*/
int f(int n) {
    if (n < 1) return 0;
    if (n <= 2) return 1;
    if (n % 2 == 0)
        return f(n - 2) + f(n - 2) + f(n - 3);
    if (n % 2 == 1)
        return f(n - 1) + f(n - 2);


}
int main() {
    int n;
    return f(n);
}