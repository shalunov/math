import FirstJump.Scalar.Internal.Choice
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Scalar.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal.Rounding RR.Internal.Energy RR.Internal.Cubical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {Γ : Type u} {A : Ctx M Γ} {i j k l : Γ → N M}
variable {a b c d e f g h m n p q r s t x y z u₀ v₀ : N M}
variable {X Y Z R T W V U : Real M}

variable {B O : Real M} {j₀ : N M}

theorem transformD (M : Model.{u}) : RR.Internal.Listing.Lottery.BiD (M:=M) transform := by
  obtain ⟨G,C,h,w⟩ := transform_borel M
  have e : RR.Internal.Listing.Lottery.fromCode M G = transform := by
    funext r X
    have t : read M G (join r X).v = (transform r X).v := by
      apply pick_spec (p:=M.atPair G (join r X).v) ((w _ _ _).mpr rfl)
      intro z u
      obtain ⟨V,W,k,_⟩ := (h.1 _).mp u
      obtain ⟨_,f⟩ := op_inj (M:=M) k
      rw [f] at u
      exact f.trans (congrArg Real.v ((w r X W).mp u).symm)
    rw [RR.Internal.Listing.Lottery.fromCode,t,view_eq]
  rw [← e]
  intro Γ A r x a b
  exact RR.Internal.Listing.Lottery.coded M G a b

theorem bit_interior (h : NonDyadic X) : Interior X := by
  obtain ⟨⟨i,_,v⟩,⟨j,_,w⟩⟩ := h 0
  have u : 0 < rank X (S j) := by
    rw [rank_next,appendBit,w,ite_eq_right nz]
    exact ltS.mpr (zle _)
  have e : S (rank X (S i)) < pow (S i) := by
    rw [rank_next,appendBit,v,ite_eq_left rfl,pow,stretch_s]
    exact evlt (rank_bound _ _)
  let n := S j ⊞ S i
  have l : rank X (S j) ≤ rank X n := by
    apply ll _ (rank_lower X (S j) (S i))
    rw [← times_pow]
    exact ll (.inl (unit_times _).symm) (times_mono (Sle.mpr (pow_pos _)) _)
  refine ⟨n,tll u l,?_⟩
  unfold n
  rw [comm,pow_add]
  exact llt (rank_refines _ _ _).2 (strict_times e (pow_pos _))

theorem strip_exists (h : Interior X) :
    ∃ ℓ, triple (1 : N M) ≤ ℓ ∧ Strip ℓ X := by
  obtain ⟨n,u,v⟩ := h
  have p : triple (1:N M) ≤ pow n := by
    have e := monoS (monoS (Sle.mpr u))
    rw [plus_one (S _),plus_one (S (0:N M))] at e
    exact ll e (Sle.mpr v)
  refine ⟨pow n,p,fun m => ?_⟩
  have t : 1 ≤ pow m ∸ rank X m := by
    apply Sle.mpr
    apply (split_lt _ _).resolve_right
    intro w
    exact nlt ((cut_le _ _).mp (anti w (zle _))) (rank_bound _ _)
  rcases total m n with a|a
  · have b (z : N M) (l : 1 ≤ z) : pow m ≤ z ⊠ pow n :=
      ll (RR.Internal.Radius.pow_mono a) (ll (.inl (unit_times _).symm) (times_mono l _))
    exact ⟨b _ (monoS (zle _)),b _ t⟩
  obtain ⟨k,rfl⟩ := apart (.inr a)
  have w := rank_refines X n k
  have g : pow k ≤ rank X (n ⊞ k) := ll (.inl (unit_times _).symm)
    (ll (times_mono (Sle.mpr u) _) w.1)
  have e : pow k ≤ pow (n ⊞ k) ∸ rank X (n ⊞ k) := by
    apply strip_add (a:=rank X (n ⊞ k))
    rw [restore (.inr (rank_bound _ _)),pow_add]
    have l := times_mono (Sle.mpr v) (pow k)
    rw [succ_mul] at l
    exact ll (monoL _ (ll (.inr (next _)) w.2)) l
  exact ⟨ll (.inl (by rw [pow_add,times_comm])) (times_mono (ll g (.inr (next _))) _),
    ll (.inl (by rw [pow_add,times_comm])) (times_mono e _)⟩

theorem cut_positive (h : x < y) : 0 < y ∸ x :=
  (split_lt _ _).resolve_right fun u => nlt ((cut_le _ _).mp (anti u (zle _))) h

theorem interior_up (a : 0 < rank X n) (b : S (rank X n) < pow n) (u : n ≤ m) :
    0 < innerWeight (pow m) (rank X m) := by
  obtain ⟨k,rfl⟩ := apart u
  have v := rank_refines X n k
  apply inner_pos (tll (positive_times a (pow_pos k)) v.1)
  rw [pow_add]
  exact llt v.2 (strict_times b (pow_pos _))

theorem separating_depth (x : Interior X) (z : Interior Z) (h : Separated X Z) :
    ∃ n, rank X n < rank Z n ∧ 0 < innerDet (pow n) (rank X n) (rank Z n) := by
  obtain ⟨i,p,q⟩ := x
  obtain ⟨j,w,v⟩ := z
  obtain ⟨k,g⟩ := h
  let m := i ⊞ j
  have r : S (rank X (k ⊞ m)) < rank Z (k ⊞ m) :=
    tll (llt (rank_refines _ _ _).2 (strict_times g (pow_pos _))) (rank_refines _ _ _).1
  exact ⟨_,trans (next _) r,positive_times (positive_times
    (positive_times (pow_pos _) (cut_positive r))
      (interior_up p q (ll (leP _ _) (leQ _ _)))) (interior_up w v (ll (leQ _ _) (leQ _ _)))⟩

theorem joined_minimum {K : Real M → Prop}
    (a : TLe R O) (p : MartinLof O Y) (h : Least K Y) :
    ∃ X, transform R X = Y ∧ MartinLof O X ∧ NonDyadic X ∧
      Least (Pull (evenTape R) (oddTape R) K) X ∧
      (∀ Z, Graph (evenTape R) (oddTape R) Z Y → Z = X) ∧
      (∀ W, Graph (evenTape R) (oddTape R) X W → W = Y) ∧
      ∃ ℓ, triple (1 : N M) ≤ ℓ ∧ Strip ℓ X := by
  have b : TLe (join (evenTape R) (oddTape R)) O := by rw [recover_pair];exact a
  obtain ⟨X,_,v,u,t,z,w⟩ := random_minimum ((join_l _ _).trans b) ((join_r _ _).trans b) p h
  exact ⟨X,w _ (transform_graph R X),v,u,t,z,w,strip_exists (bit_interior u)⟩

end FirstJump.Scalar.Internal
