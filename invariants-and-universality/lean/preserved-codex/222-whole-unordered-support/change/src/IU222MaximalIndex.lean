import IU222InternalPartitions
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

theorem achievedD (G : M.obj) (E : Real M) (n b d : N M) :
    LocalPred M (Achieved G E n b d) := by
  intro Γ A k h
  refine D.congr ?_ (fun z => (achieved_iff G E n b d (k z)).symm)
  apply D.ex
  apply D.and (lookup_fixedD G E n b d (V.last A))
  apply D.allN
  apply thinD (Num.norm (V.last A.up))
  apply D.neg
  apply D.allN
  let j := Num.norm (V.last A.up.up.up.up)
  let i := Num.norm (V.last A.up.up.up.up.up)
  let r := (RV.view (V.last A.up.up.up)).up.up
  let a := (V.last A).up.up.up.up.up
  exact (j.lt h.up.up.up.up.up).imp (D.exN ((i.lt (Num.const _)).and
    ((lookupD a i r).eq j.up)))

theorem hits_bound (t : Indices M T) (w : HitsAll T n k r) : k ≤ n := by
  let f := fun j => minim (fun i => i < n ∧ T i r = j)
  have h : Inside f := by
    apply graph_exists
    apply minD
    let i := Num.norm (V.last (base M))
    exact (i.lt (Num.const _)).and ((t i (RV.const _)).eq (Num.norm (V.root M)).up)
  have u (j) (l : j < k) : f j < n ∧ T (f j) r = j :=
    (min_spec (P:=fun i => i < n ∧ T i r = j)
      (fun i => (i.lt (Num.const _)).and ((t i (RV.const _)).eq (Num.const _))) (w j l)).1
  have a (m : N M) : IU821FO.Card (fun i => i < m) m :=
    IU821FO.Lists.card (f:=id) ⟨fun _ _ _ _ e => e,fun i =>
      ⟨fun v => ⟨_,v,rfl⟩,fun ⟨j,l,e⟩ => (show j = i from e) ▸ l⟩⟩
      (Computes.ident (o:=id)).1
  apply (a k).le (a n) h (fun j l => (u j l).1)
  intro i j l m e
  exact (u _ l).2.symm.trans ((congrArg (fun k => T k r) e).trans (u _ m).2)

theorem maximal_index (ad : AD M) (G : M.obj) (E : Real M) (n b d : N M) :
    ∃ k T, FixedIndex G E n b d T ∧ AE M (HitsAll T n k) ∧ ¬ Achieved G E n b d (S k) := by
  have l : Achieved G E n b d 0 := by
    refine ⟨fun _ _ => 0,⟨fun _ _ => Num.const _,fun _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ _ => rfl⟩,?_⟩
    exact vacuous_null (fun _ z => z (fun i h => (lt0 i h).elim))
  have y : Bounded (Achieved G E n b d) := by
    refine ⟨S n,?_⟩
    rintro k ⟨T,t,h⟩
    obtain ⟨r,g⟩ := ((raw_law ad (hitsD t.1 _ _)).mpr h).choose
    exact ltS.mpr (hits_bound t.1 g)
  obtain ⟨k,⟨T,t,h⟩,z⟩ := max_index (achievedD G E n b d) l y
  exact ⟨k,T,t,(raw_law ad (hitsD t.1 _ _)).mpr h,z⟩

end Directions
end IU222FO.Decode
