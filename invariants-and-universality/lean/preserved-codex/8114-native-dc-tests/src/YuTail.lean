import YuConull

/-! The first tail selector is an actual graph in M. The inverse reduction
uses one prefix code of M, even if the least successful shift is nonstandard. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114.Exit
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i : Γ → N M} {x y : Γ → Real M}

theorem cut_plus (m b : N M) : cut (plus m b) m = b := by
  apply D.ind (r:=fun a => cut (plus a b) a = b) _ (by rw [zp,cut0]) _ m
  · let a := Num.norm (V.root M)
    exact ((a.add (Num.const b)).cut a).eq (Num.const _)
  intro i ih
  rw [sp,cutss,ih]

theorem tail_same (r : Real M) (m : N M) :
    TLe (tail r m) r ∧ TLe r (tail r m) := by
  refine ⟨((Computes.self (bitIn r)).ap ((kon m).add ident)).cong
    (fun j => (tail_bit r m j).symm),?_⟩
  apply (ident.iflt (kon m) ((kon (Cyl r m)).look ident)
    ((Computes.self (bitIn (tail r m))).ap (ident.cut (kon m)))).cong
  intro i
  by_cases h : i < m
  · rw [ite_eq_left h]
    exact look_tab (bitIn r) h
  rw [ite_eq_right h]
  obtain ⟨b,rfl⟩ := apart ((total m i).resolve_right h)
  rw [cut_plus,tail_bit]

def Good (T r : Real M) (m : N M) := ∀ n, bit T (Cyl (tail r m) n) = 1
def shift (T r : Real M) := minim (Good T r)
def selected (T r : Real M) := tail r (shift T r)

theorem goodD (t : RV A x) (u : RV A y) (m : Num A i) :
    D A (fun z => Good (x z) (y z) (i z)) := by
  apply D.allN
  exact (bitD t.up (cylD (tailD u.up m.up) (Num.norm (V.last _)))).eq (Num.const 1)

theorem selectedD (t : RV A x) (u : RV A y) :
    RV A (fun z => selected (x z) (y z)) :=
  tailD u (minD (P:=fun z => Good (x z) (y z))
    (goodD t.up u.up (Num.norm (V.last _))))

theorem selected_graph (M : Model.{u}) :
    ∃ F : M.obj, ∀ z, M.mem z F ↔ ∃ T r : Real M,
      z = M.ordered (M.ordered T.v r.v) (selected T r).v := by
  let R := M.power M.omega
  let S := M.sUnion (M.pair (M.power (M.power R)) R)
  have d : D (base M) (fun z => ∃ T r : Real M,
      z = M.ordered (M.ordered T.v r.v) (selected T r).v) := by
    apply D.exR; apply D.exR
    let t := (RV.view (V.last (base M))).up
    let u := RV.view (V.last (base M).up)
    exact (V.root M).up.up.eq ((t.v.ord u.v).ord (selectedD t u).v)
  obtain ⟨F,v⟩ := sep (M.power (M.power S)) d
  refine ⟨F,fun z => (v z).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨T,r,rfl⟩ := h
  apply pair_bound
  · exact (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),
      pair_bound ((M.power_spec _ _).mpr T.sub) ((M.power_spec _ _).mpr r.sub)⟩
  exact (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),
    (M.power_spec _ _).mpr (selected T r).sub⟩

theorem first_tail {X T r : Real M} {k d : N M}
    (u : TLe T X) (l : k < pow d) (h : Cap (treeOpen T) d k) (z : MartinLof X r) :
    (∀ n, bit T (Cyl (selected T r) n) = 1) ∧
    (∀ m, m < shift T r → ¬ Good T r m) ∧ TLe (selected T r) r ∧ TLe r (selected T r) := by
  have p := min_spec (P:=Good T r) (fun n => goodD (RV.const _) (RV.const _) n)
    (tree_recurrence u l h z)
  exact ⟨p.1,p.2,tail_same _ _⟩

end IU8114.Exit
