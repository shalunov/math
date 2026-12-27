import IU873Density
/-! Internal finite-change zero-one by overwriting one prefix.
A null budget of precision j for the complement is obtained from
a single density cylinder of relative deficit at most 2^(-j). -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4400000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}

variable {j k : Γ → N M} {y : Γ → Real M}
open IU873.Machine (matchesAt matchesD matchesL matches_mono matches_union preimage Found foundD padded paddedD totalCount spillCount Spill spillR Passed Leak Crosses)

open IU873.Machine (Recovers PieceDomain inverse_window)
variable {B W s r C : Real M} {G : M.obj} {p q J w n m : N M}

def splice (n : N M) (r a : Real M) := tape (fun i => if i < n then bit r i else bit a i)

theorem spliceV (n : N M) (r : Real M) (u : RV A x) :
    RV A (fun t => splice n r (x t)) := by
  let i := Num.norm (V.last A)
  exact FnV.tape (t:=fun t j => if j < n then bit r j else bit (x t) j)
    (Num.cond (i.lt (Num.const n)) (bitD (RV.const r) i) (bitD u.up i))

theorem splice_bit (n : N M) (r a : Real M) (i : N M) :
    bit (splice n r a) i = if i < n then bit r i else bit a i := by
  let u := Num.norm (V.root M)
  have h : Inside (fun i => if i < n then bit r i else bit a i) :=
    graph_exists (Num.cond (u.lt (Num.const n)) (bitD (RV.const r) u) (bitD (RV.const a) u))
  rw [splice,h.bit_tape]
  split <;> exact bit_bool _ _

theorem splice_head (n : N M) (r a : Real M) : Agree r (splice n r a) n :=
  fun i h => by rw [splice_bit,ite_eq_left h]

theorem splice_agree (n : N M) (r : Real M) {a b : Real M} (h : Agree a b m) :
    Agree (splice n r a) (splice n r b) m := by
  intro i l
  rw [splice_bit,splice_bit,h i l]

theorem splice_inj (n : N M) (r : Real M) {a b : Real M}
    (h : Agree (splice n r a) (splice n r b) m) (v : Agree a b n) : Agree a b m := by
  intro i t
  by_cases q : i < n
  · exact v i q
  simpa only [splice_bit,ite_eq_right q] using h i t

theorem splice_size (n m : N M) (r : Real M) {P : Real M → Prop}
    (d : Region M P) (l : Local m P) :
    size (fun a => P (splice n r a)) m ≤ stretch (size P m) n := by
  let f := fun w => cp (Cyl (splice n r (unword w)) m) (Cyl (unword w) n)
  let x := unwordD (Num.norm (V.root M))
  have a : Inside f := graph_exists ((cylD (spliceV n r x) (Num.const _)).cp
    (cylD x (Num.const _)))
  have b : Region M (fun z => P (splice n r z)) := fun u => d (spliceV n r u)
  apply (size_card b m).le (copy_count (slice_local d m) (size_card d m) n) a
  · rintro _ ⟨y,rfl,t⟩
    exact ⟨_,_,rfl,⟨_,rfl,l _ _ (splice_agree n r (unword_agree y m)) t⟩,_,rfl⟩
  rintro _ _ ⟨y,rfl,_⟩ ⟨z,rfl,_⟩ e
  obtain ⟨p,q⟩ := cp_inj e
  exact seg_unword_inj (n:=m) ⟨y,rfl⟩ ⟨z,rfl⟩
    (seg_iff.mpr (splice_inj n r (cyl_same.mp p) (cyl_same.mp q)))

def TailStable (P : Real M → Prop) :=
  ∀ x y, (∃ n, ∀ i, n ≤ i → bit x i = bit y i) → P x → P y

theorem stable_full (ad : AD M) {P : Real M → Prop}
    (d : Region M P) (s : TailStable P) (h : Positive P) : Fair M P := by
  obtain ⟨W,_,u,v⟩ := positive_closed ad d h
  apply (fair_iff _).mpr
  intro j
  obtain ⟨n,r,x,t⟩ := dense_cylinder u j
  let w := Cyl r n
  let F := part W n w
  have e : lo w = n := lo_tab _ _
  apply pack_thin (F:=fun m a => F m (splice n r a))
    (fun m a => partD W n (Num.const _) m (spliceV n r a))
    (fun _ _ _ p => partL _ _ _ _ _ _ (splice_agree _ _ p))
    (fun l _ => part_mono _ _ _ l _)
  · intro m
    have b := t m
    rw [e,stretch_assoc] at b
    exact ll (stretch_mono j (splice_size n m r
      (fun a => partD W n (Num.const w) (Num.const m) a) (partL _ _ _ _))) b
  intro a g
  have z : OpenAt W 0 (splice n r a) := by
    apply byContradiction
    intro q
    exact g (s _ _ ⟨n,fun i l => by rw [splice_bit,ite_eq_right (nlt l)]⟩ (v _ q))
  obtain ⟨m,b⟩ := (covered _ _ _).mp z
  have p := splice_head n r a
  exact ⟨plus n m,ll (.inl e) (leP _ _),(own r n).transfer
    (by rw [show lo (Cyl r n) = n from lo_tab _ _];exact p),stage_mono (leQ _ _) _ b,
    (stageL W 0 n).neg _ _ p (fun l => x (stage_open _ l))⟩

theorem zero_one (ad : AD M) {P : Real M → Prop} (d : Region M P) (s : TailStable P) :
    Fair M P ∨ Fair M (fun z => ¬P z) :=
  or_iff_not_imp_right.mpr (stable_full ad d s)

end IU873
