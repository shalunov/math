import IU1853DenseMono

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

/-- Prefix each coordinate by its own cone root. Only the root
heights are shared. Representative heights remain unrestricted. -/
theorem lift_cone_matrix {ι : Type} {s : ℕ → ℕ} {q : ℕ} {r : ι → BinNode}
    (hr : r ∈ vectorLevel s q) {c : (ι → BinNode) → Bool} {u : ι → BinNode}
    {k : ℕ} {b : Bool}
    (h : DominatingMatrix (fun x => c (fun i => r i ++ x i)) u k b) :
    DominatingMatrix c (fun i => r i ++ u i) (s q + k) b := by
  obtain ⟨X,hd,hc⟩ := h
  refine ⟨fun i => (fun v => r i ++ v) '' X i,?_,?_⟩
  · intro i y hy hp
    obtain ⟨w,rfl⟩ := hp
    rw [List.append_assoc,List.length_append,hr i] at hy
    obtain ⟨v,hv,p,he⟩ := hd i (u i ++ w) (Nat.add_left_cancel hy) (List.prefix_append _ _)
    refine ⟨r i ++ v,⟨v,hv,rfl⟩,p,?_⟩
    rw [List.append_assoc (r i) (u i) w,List.append_assoc,he]
  · intro z hz
    choose x hx he using hz
    exact (congrArg c (funext he)).symm.trans (hc x hx)

/-- Apply the root dichotomy to the full product of the prescribed
cones, with the tail of the original level schedule. -/
theorem cone_mono {ι : Type} [Finite ι] [Nonempty ι] (h : OneHD ι)
    {s : ℕ → ℕ} (hs : StrictMono s) {q : ℕ} {r : ι → BinNode}
    (hr : r ∈ vectorLevel s q) (c : (ι → BinNode) → Bool) :
    ∃ d ≥ q, ∃ t ∈ vectorLevel s d, Extends r t ∧
      ∃ b : Bool, ∀ n ≥ d, DominatingMatrix c t (s n) b := by
  let p (j : ℕ) := s (q+j) - s q
  have hp (j : ℕ) : s q + p j = s (q+j) :=
    Nat.add_sub_of_le (hs.monotone (Nat.le_add_right q j))
  have hstrict : StrictMono p := by
    intro i j hij
    refine Nat.lt_of_add_lt_add_left (show s q + p i < s q + p j from ?_)
    rw [hp,hp]
    exact hs (Nat.add_lt_add_left hij q)
  obtain ⟨d,u,hu,b,hall⟩ :=
    dense_mono h hstrict (Nat.sub_self (s q)) (fun x => c (fun i => r i ++ x i))
  refine ⟨q+d,Nat.le_add_right q d,fun i => r i ++ u i,?_,
    fun i => List.prefix_append _ _,b,?_⟩
  · intro i
    rw [List.length_append,hr i,hu i,hp]
  · intro n hn
    have hqn := (Nat.le_add_right q d).trans hn
    have hdn : d ≤ n-q := by omega
    have hm := lift_cone_matrix (c := c) hr (hall (n-q) hdn)
    rwa [hp,Nat.add_sub_of_le hqn] at hm

#print axioms lift_cone_matrix
#print axioms cone_mono

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
