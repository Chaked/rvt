import stainless.collection._

def fib(n: BigInt): BigInt = {
  if (n <= 0) 0
  else if (n == 1) 1
  else fib(n-1) + fib(n-2)
}


def fib2(n: BigInt): BigInt = {
  if (n <= 0) 0
  else if (n <= 2) 1
  else fib2(n-3) + fib2(n-2) + fib2(n-2)
}

def fib3_aux (n: BigInt): BigInt = {
	val x = n-1
	if (x > 4 && x < 7) return fib3(n-3) + fib3(n-2) + fib3(n-2)
	else return fib3(n-1) + fib3(n-2)
}

def fib3(n: BigInt): BigInt = {
  if (n <= 0) return 0
  else if (n <= 2) return 1
  return fib3_aux(n) 
}

def fib4(n: BigInt): BigInt = {
  if (n <= 0)  0
  else if (n <= 2)  1
  else if ((n % 2) == 1)  fib4(n-3) + fib4(n-2) + fib4(n-2)
  else  fib4(n-1) + fib4(n-2) 
}

def fib5(n: BigInt): BigInt = {
  if (n <= 0) return 0
  else if (n <= 2) return 1
  val f1 = fib5(n-1)
  val f2 = fib5(n-2)
  val f3 = fib5(n-3)
  if ((n % 2) == 1) return f3+f2+f2
  else return f1+f2 
}
