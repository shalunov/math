import IU13BNativeMSLiteralFactorLift
import IU13BNativeMSCompatibleEdges

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

theorem native_ordinal_edge_reads_original_record
    {I S Lo Hi Y H P W DH DP i c j F F' T T' L L' : M.obj}
    (lo : M.Map Lo I S) (hi : M.Map Hi I S)
    (ym : M.Map Y S W) (hm : M.Map H S DH) (pm : M.Map P I DP)
    (read : NativeFactorEdgeRead M Lo Hi Y H P i c)
    (f : NativeIndexedOrdinalFactor M c j)
    (a : M.app H (M.app Lo i) = M.ordered F (M.ordered T L))
    (b : M.app H (M.app Hi i) = M.ordered F' (M.ordered T' L')) :
    NativeOrdinalFactorRecord M (M.app Y (M.app Hi i)) T T' L L' (M.app P i) j := by
  obtain ⟨s,t,X,r,l,u,F₀,F₁,S₀,S₁,K₀,K₁,_,_,ls,ht,y,hl,hu,pr,rfl,rfl,lex,uex,arg⟩ := read
  have low := a.symm.trans ((congrArg (M.app H) (map_at lo ls)).trans ((map_at hm hl).trans lex))
  have high := b.symm.trans ((congrArg (M.app H) (map_at hi ht)).trans ((map_at hm hu).trans uex))
  obtain ⟨_,cl⟩ := ordered_inj (M := M) low
  obtain ⟨_,ch⟩ := ordered_inj (M := M) high
  obtain ⟨eqT,eqL⟩ := ordered_inj (M := M) cl
  obtain ⟨eqT',eqL'⟩ := ordered_inj (M := M) ch
  subst S₀
  subst S₁
  subst K₀
  subst K₁
  rw [←map_at ym y,←map_at hi ht,←map_at pm pr] at arg
  obtain ⟨B,D,D',E,E',p,q,r⟩ := f
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := native_factor_arguments_unique q arg
  exact r

/-- Simultaneous receiving mount of the entire exact old factor family.
The receiving power diagrams are actual model sets on the same keys;
each factor is the literal check of the already constructed old
factor, including all acquiring new representatives. The checked
factor roster is the original graph, not a newly selected family. -/
theorem native_actual_receiving_original_factor_family
    {P₀ : Order M.toSets} (A : Presentation P₀) {G : Set M.obj} (g : Generic P₀ G)
    {κ α S I Lo Hi Y N H P C J DY DN DH DP DJ : M.obj}
    (hk : M.Ordinal κ) (wk : M.mem M.omega κ) (oa : M.Ordinal α)
    (small : Small M κ A.carrier)
    (lo : M.Map Lo I S) (hi : M.Map Hi I S)
    (ym : M.Map Y S DY) (nm : M.Map N S DN) (hm : M.Map H S DH)
    (pm : M.Map P I DP) (jm : M.Map J I DJ)
    (rows : ∀ s, M.mem s S →
      PowerFilter M (M.app Y s) (M.app N s) ∧ PowerDecision M (M.app Y s) (M.app N s) ∧
      CompleteOn M κ (M.app N s) ∧ (∀ D, M.mem D (M.app N s) → M.sub D (M.app Y s)) ∧
      NativeOrdinalPowerPack M (M.app Y s) (M.app N s) α (M.app H s))
    (edges : ∀ i, M.mem i I →
      NativeWeakRestriction M (M.app Y (M.app Hi i)) (M.app Y (M.app Lo i))
        (M.app N (M.app Hi i)) (M.app N (M.app Lo i)) (M.app P i) ∧
      NativeFactorEdgeRead M Lo Hi Y H P i (M.app C i) ∧ NativeIndexedOrdinalFactor M (M.app C i) (M.app J i)) :
    let E := extension A g
    let e : Inclusion M E := ⟨check A g,fun _ _ q => check_injective A g q,old_members A g⟩
    ∃ W DE N' H', E.Map N' (e.j S) W ∧ E.Map H' (e.j S) DE ∧
      E.Map (e.j P) (e.j I) (e.j DP) ∧ E.Map (e.j J) (e.j I) (e.j DJ) ∧
      (∀ s, M.mem s S →
        NativeSupportLift e (M.app Y s) (M.app N s) (E.app N' (e.j s)) ∧
        ∀ F T L, M.app H s = M.ordered F (M.ordered T L) →
          ∃ F' L', E.app H' (e.j s) = E.ordered F' (E.ordered (e.j T) L') ∧
            OrdPowerPresentation E (e.j (M.app Y s)) (E.app N' (e.j s)) (e.j α) F' (e.j T) L' ∧
            ∀ f, M.mem f F → E.app L' (e.j f) = e.j (M.app L f)) ∧
      ∀ i F F' T T' L L' X X' R R', M.mem i I →
        M.app H (M.app Lo i) = M.ordered F (M.ordered T L) →
        M.app H (M.app Hi i) = M.ordered F' (M.ordered T' L') →
        E.app H' (e.j (M.app Lo i)) = E.ordered X (E.ordered (e.j T) R) →
        E.app H' (e.j (M.app Hi i)) = E.ordered X' (E.ordered (e.j T') R') →
        NativeOrdinalFactorRecord E (e.j (M.app Y (M.app Hi i))) (e.j T) (e.j T') R R'
          (E.app (e.j P) (e.j i)) (E.app (e.j J) (e.j i)) := by
  let E := extension A g
  let e : Inclusion M E := ⟨check A g,fun _ _ q => check_injective A g q,old_members A g⟩
  obtain ⟨W,DE,N',H',nm',hm',lift⟩ := native_small_lift_of_original_ordinal_bank A g hk wk oa small ym nm hm rows
  have filtr s (ss : M.mem s S) : PowerFilter E (e.j (M.app Y s)) (E.app N' (e.j s)) := by
    obtain ⟨f,d,c,sc,_⟩ := rows _ ss
    obtain ⟨ν,vf,_,_,n⟩ := small_extension_support_measure A g hk wk small f d c sc
    have eq : ν = E.app N' (e.j s) := E.laws.ext _ _ (fun y => (n y).trans ((lift _ ss).1 y).symm)
    exact eq ▸ vf
  have oldRead s (ss : M.mem s S) {F T L : M.obj} (e : M.app H s = M.ordered F (M.ordered T L)) :
      OrdPowerPresentation M (M.app Y s) (M.app N s) α F T L := by
    obtain ⟨f,t,l,_,rfl,h,r⟩ := (rows _ ss).2.2.2.2
    obtain ⟨rfl,t'⟩ := ordered_inj (M := M) (e.symm.trans h)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) t'
    exact (native_ordinal_power_record_exact (rows _ ss).2.2.2.1).mp r
  refine ⟨W,DE,N',H',nm',hm',map_image e pm,map_image e jm,lift,?_⟩
  intro i F F' T T' L L' X X' R R' ii a b c d
  have ls := (lo.2 _ ii).1
  have hs := (hi.2 _ ii).1
  obtain ⟨X₀,R₀,e₀,p₀,r₀⟩ := (lift _ ls).2 _ _ _ a
  obtain ⟨X₁,R₁,e₁,p₁,r₁⟩ := (lift _ hs).2 _ _ _ b
  obtain ⟨rfl,eq₀⟩ := ordered_inj (M := E) (c.symm.trans e₀)
  obtain ⟨_,rfl⟩ := ordered_inj (M := E) eq₀
  obtain ⟨rfl,eq₁⟩ := ordered_inj (M := E) (d.symm.trans e₁)
  obtain ⟨_,rfl⟩ := ordered_inj (M := E) eq₁
  obtain ⟨q,edge,j⟩ := edges _ ii
  rw [app_image e pm ii,app_image e jm ii]
  exact native_given_factor_check_of_support_lifts e (oldRead _ ls a) (oldRead _ hs b)
    q.1 (native_ordinal_edge_reads_original_record lo hi ym hm pm edge j a b)
    p₀ p₁ r₀ r₁ q.2.2 (rows _ hs).1 (rows _ hs).2.2.2.1
    (lift _ ls).1 (lift _ hs).1 (filtr _ ls) (filtr _ hs)

end IU13B1.NativeProjection
