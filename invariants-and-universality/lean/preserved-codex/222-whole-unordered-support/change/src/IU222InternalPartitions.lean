import IU222DirectionFree
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


variable {T : N M → Real M → N M}

def FixedIndex (G : M.obj) (E : Real M) (n b d : N M) (T : N M → Real M → N M) :=
  Indices M T ∧
  (∀ r i, Safe E r → i < n → ∀ m w, T i r = T (mate G n r (change m w r) i) (change m w r)) ∧
  ∀ r i, Safe E r → i < n → ∀ p q, p < d → q < d → p ≠ q →
    let t := shear b d p q 0 r
    T i r = T (mate G n r t i) t

def lookupIndex (M : Model.{u}) (a : M.obj) (i : N M) (r : Real M) :=
  minim (fun j => Marked M a i j r)

theorem lookupD {a : Γ → M.obj} {i : Γ → N M} {r : Γ → Real M}
    (p : V A a) (q : Num A i) (u : RV A r) :
    Num A (fun z => lookupIndex M (a z) (i z) (r z)) :=
  minD (P:=fun z j => Marked M (a z) (i z) j (r z))
    (markedD p.up q.up (Num.norm (V.last _)) u.up)

theorem lookup_code (h : Indices M T) : ∃ a, lookupIndex M a = T := by
  obtain ⟨a,u⟩ := stages_code (H:=fun i j r => j = T i r) (fun i j r => j.eq (h i r))
  refine ⟨a,?_⟩
  funext i r
  exact (u i _ r).mp (min_spec (P:=fun j => Marked M a i j r)
    (fun j => markedD (V.const _) (Num.const _) j (RV.const _))
    ⟨_,(u i _ r).mpr rfl⟩).1

def HitsAll (T : N M → Real M → N M) (n k : N M) (r : Real M) :=
  ∀ j, j < k → ∃ i, i < n ∧ T i r = j

def Achieved (G : M.obj) (E : Real M) (n b d k : N M) :=
  ∃ T, FixedIndex G E n b d T ∧ Vanishes (fun r => ¬ HitsAll T n k r)

theorem achieved_iff (G : M.obj) (E : Real M) (n b d k : N M) :
    Achieved G E n b d k ↔ ∃ a, FixedIndex G E n b d (lookupIndex M a) ∧
      Vanishes (fun r => ¬ HitsAll (lookupIndex M a) n k r) := by
  constructor
  · rintro ⟨T,h,e⟩
    obtain ⟨a,rfl⟩ := lookup_code h.1
    exact ⟨a,h,e⟩
  rintro ⟨a,h,e⟩
  exact ⟨_,h,e⟩

theorem hitsD (t : Indices M T) (n k : N M) : Region M (HitsAll T n k) := by
  intro Γ A r u
  let j := Num.norm (V.last A)
  let i := Num.norm (V.last A.up)
  exact D.allN ((j.lt (Num.const _)).imp (D.exN ((i.lt (Num.const _)).and
    ((t i u.up.up).eq j.up))))

theorem lookup_fixedD (G : M.obj) (E : Real M) (n b d : N M) {a : Γ → M.obj}
    (p : V A a) : D A (fun z => FixedIndex G E n b d (lookupIndex M (a z))) := by
  let r := RV.view (V.last A)
  let i := Num.norm (V.last A.up)
  let m := Num.norm (V.last A.up.up)
  let w := Num.norm (V.last A.up.up.up)
  let q := r.up.up.up
  let v := i.up.up
  let c := p.up.up.up.up
  let x := lookupD c v q
  let h := (clearD acts E r.up)
  let l := i.lt (Num.const n)
  unfold FixedIndex
  refine D.congr (D.and ?_ ?_) (fun z => (and_iff_right (show Indices M (lookupIndex M (a z)) from fun i r => lookupD (V.const _) i r)).symm)
  · let s := addD q (clipD m.up (unwordD w))
    exact D.allR (D.allN (h.imp (l.imp (D.allN (D.allN
      (x.eq (lookupD c (mateD G n q s v) s)))))))
  let s := shearD (Num.const b) (Num.const d) m.up w (Num.const 0) q
  exact D.allR (D.allN (h.imp (l.imp (D.allN (D.allN ((m.up.lt (Num.const d)).imp
    ((w.lt (Num.const d)).imp ((m.up.eq w).neg.imp (x.eq (lookupD c (mateD G n q s v) s))))))))))

end Directions
end IU222FO.Decode
