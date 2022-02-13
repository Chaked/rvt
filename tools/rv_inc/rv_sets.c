// include this file and run: 
// cbmc --unwind <num> --no-unwinding-assertions <file.rv.c> > depth.txt & grep depth depth.txt

// does A contain B ? 
_Bool set_contains(int* A, int sizeA, int* B, int sizeB) {  
  for (int i = 0; i < sizeB; ++i) {
	  char ok = 0;
	  for (int j = 0; j < sizeA; ++j)
		if (B[i] == A[j]) {
		  ok = 1;
		  break;
	  }
	  if (!ok) return 0; 
  }  
  return 1;
}

_Bool set_equal(int* A, int sizeA, int* B, int sizeB) {
	return 
		set_contains(A, sizeA, B, sizeB) && 
		set_contains(B, sizeB, A, sizeA);
}
