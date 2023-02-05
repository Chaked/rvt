import stainless.collection._

def fibS(n: BigInt, i: Boolean): BigInt = {
  if (n <= 0) 0
  else if (n == 1) 1
  else fibS(n-1,!i) + fibS(n-2,!i)
}


def fibS3(n: BigInt, i: Boolean): BigInt = {
  if (n <= 0) return 0
  else if (n <= 2) return 1
  if (i) return fibS3(n-3,!i) + fibS3(n-2,!i) + fibS3(n-2,!i)
  else return fibS3(n-1,!i) + fibS3(n-2,!i) 
}
