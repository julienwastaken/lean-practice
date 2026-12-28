# Natural Number Game Solutions

My solutions to the [Natural Number Game](https://adam.math.hhu.de/#/g/leanprover-community/nng4) (Lean 4).

**Progress:** Tutorial World ✓ · Addition World ✓ · Multiplication World ✓ · Implication World ✓

---

## Tutorial World

### Level 1

```lean
rfl
```

### Level 2

```lean
rw [h]
rfl
```

### Level 3

```lean
rw [two_eq_succ_one]
rw [one_eq_succ_zero]
rfl
```

### Level 4

```lean
rw [← one_eq_succ_zero]
rw [← two_eq_succ_one]
rfl
```

### Level 5

```lean
rw [add_zero]
rw [add_zero]
rfl
```

### Level 6

```lean
rw [add_zero c]
rw [add_zero]
rfl
```

### Level 7

```lean
rw [one_eq_succ_zero]
rw [add_succ]
rw [add_zero]
rfl
```

### Level 8

```lean
rw [two_eq_succ_one]
rw [four_eq_succ_three]
rw [← two_eq_succ_one]
rw [two_eq_succ_one]
rw [add_succ]
rw [one_eq_succ_zero]
rw [add_succ]
rw [add_zero]
rw [succ_eq_add_one]
rw [succ_eq_add_one]
rw [succ_eq_add_one]
rw [succ_eq_add_one]
rw [one_eq_succ_zero]
rw [add_succ]
rw [add_succ]
rw [add_succ]
rw [add_succ]
rw [add_zero]
rw [add_zero]
rw [add_zero]
rw [add_zero]
rw [← one_eq_succ_zero]
rw [← two_eq_succ_one]
rw [← three_eq_succ_two]
rfl
```

---

## Addition World

### Level 1

```lean
induction n with d hd
rw [add_zero]
rfl
rw [add_succ]
rw [hd]
rfl
```

### Level 2

```lean
induction b with b hb
rw [add_zero]
rw [add_zero]
rfl
rw [add_succ]
rw [hb]
rw [add_succ]
rfl
```

### Level 3

```lean
induction b with d hd
rw [add_zero]
rw [zero_add]
rfl
rw [add_succ]
rw [hd]
rw [succ_add]
rfl
```

### Level 4

```lean
induction c with d hd
rw [add_zero]
rw [add_zero]
rfl
rw [add_succ]
rw [add_succ]
rw [add_succ]
rw [hd]
rfl
```

### Level 5

```lean
rw [add_assoc]
rw [add_comm b]
rw [← add_assoc]
rfl
```

---

## Multiplication World

### Level 1

```lean
rw [one_eq_succ_zero]
rw [mul_succ]
rw [mul_zero]
rw [zero_add]
rfl
```

### Level 2

```lean
induction m with d hd
rw [mul_zero]
rfl
rw [mul_succ]
rw [hd]
rw [add_zero]
rfl
```

### Level 3

```lean
induction b with d hd
rw [mul_zero]
rw [mul_zero]
rw [add_zero]
rfl
rw [mul_succ]
rw [mul_succ]
rw [hd]
rw [add_succ]
rw [add_succ]
rw [add_assoc]
rw [add_comm d]
rw [← add_assoc]
rfl
```

### Level 4

```lean
induction b with d hd
rw [mul_zero]
rw [zero_mul]
rfl
rw [mul_succ]
rw [succ_mul]
rw [hd]
rfl
```

### Level 5

```lean
induction m with d hd
rw [mul_zero]
rfl
rw [mul_succ]
rw [succ_eq_add_one]
rw [hd]
rfl
```

### Level 6

```lean
rw [two_eq_succ_one]
rw [succ_mul]
rw [one_mul]
rfl
```

### Level 7

```lean
induction b with d hd
rw [zero_add]
rw [mul_zero]
rw [zero_add]
rfl
rw [mul_succ]
rw [succ_add]
rw [mul_succ]
rw [hd]
rw [add_assoc]
rw [add_assoc]
rw [add_comm a]
rfl
```

### Level 8

```lean
rw [mul_comm a]
rw [mul_comm b]
rw [← mul_add]
rw [mul_comm]
rfl
```

### Level 9

```lean
induction c with d hd
rw [mul_zero]
rw [mul_zero]
rw [mul_zero]
rfl
rw [mul_succ]
rw [mul_succ]
rw [hd]
rw [mul_add]
rfl
```

---

## Implication World

### Level 1

```lean
exact h1
```

### Level 2

```lean
rw [zero_add] at h
rw [zero_add] at h
exact h
```

### Level 3

```lean
apply h2 at h1
exact h1
```

### Level 4

```lean
rw [four_eq_succ_three] at h
rw [← succ_eq_add_one] at h
apply succ_inj at h
exact h
```

### Level 5

```lean
apply succ_inj
rw [succ_eq_add_one]
rw [← four_eq_succ_three]
exact h
```

### Level 6

```lean
intro h
exact h
```

### Level 7

```lean
intro a
rw [← succ_eq_add_one] at a
rw [← succ_eq_add_one] at a
apply succ_inj at a
exact a
```

### Level 8

```lean
apply h2 at h1
exact h1
```

### Level 9

```lean
intro h
rw [one_eq_succ_zero] at h
apply zero_ne_succ at h
exact h
```

### Level 10

```lean
symm
apply zero_ne_one
```

### Level 11

```lean
rw [add_succ]
rw [add_succ]
rw [add_zero]
intro h
repeat apply succ_inj at h
apply zero_ne_succ at h
exact h
```
