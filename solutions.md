# Natural Number Game Solutions

My solutions to the [Natural Number Game](https://adam.math.hhu.de/#/g/leanprover-community/nng4) (Lean 4).

## Tutorial World

### Level 1: The `rfl` tactic

```lean
rfl
```

### Level 2: The `rw` tactic

```lean
rw [h]
rfl
```

### Level 3: Numbers

```lean
rw [two_eq_succ_one]
rw [one_eq_succ_zero]
rfl
```

### Level 4: Rewriting backwards

```lean
rw [← one_eq_succ_zero]
rw [← two_eq_succ_one]
rfl
```

### Level 5: Adding zero

```lean
rw [add_zero]
rw [add_zero]
rfl
```

### Level 6: Precision rewriting

```lean
rw [add_zero c]
rw [add_zero]
rfl
```

### Level 7: add_succ

```lean
rw [one_eq_succ_zero]
rw [add_succ]
rw [add_zero]
rfl
```

### Level 8: 2 + 2 = 4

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
