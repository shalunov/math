import ChartSigma874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU862.Native.Arithmetic IU862.Native.Iteration IU882
variable {k i j m : N B}

variable {I X Y U T R C Z F W H L e x y g : B.obj}
variable (z : ZF B.toSets)

variable {E D P K O a μ : B.obj}
open IU862.Native.Bridge IU822Internal.DiagProb
open IU.SmallTests.DMeasure
variable {s v r : B.obj}
include z

theorem sigma_identity (hc : maps B.toSets B.omega B.two C) :
    cylinderSigma D ↔ IU.SmallTests.BaseSigma D C B.omega := by
  constructor
  · intro q
    refine ⟨⟨fun _ m x p => (codes_binary z hc).mp (q.1 _ m x p),?_,?_,?_,?_⟩,
      fun _ _ a b => sigma_contains z hc q a b⟩
    · apply sigma_contains (s:=B.empty) z hc q
      · exact ⟨_,_,sm_two z,z.infinity.1.1,(sm_map z).mpr (z.map_empty _)⟩
      · exact fun x => ⟨fun h => ⟨h,fun _ v => False.elim (B.empty_spec _ v)⟩,And.left⟩
    · intro a b m t
      obtain ⟨v,h,p⟩ := q.2.2.1 _ m
      have e : v = b := B.ext _ _ (fun x => (p x).trans
        ((and_congr (codes_binary z hc) Iff.rfl).trans (t x).symm))
      exact e ▸ h
    · exact fun _ _ _ p w e => sigma_join z q p w e
    · intro f x m a
      obtain ⟨v,t,h⟩ := q.2.2.2 _ ((code_sequence z).mpr m)
      have e : v = x := B.ext _ _ (fun y => (code_union.mp h y).trans (a y).symm)
      exact e ▸ t
  · rintro ⟨q,t⟩
    refine ⟨fun a m x b => (codes_binary z hc).mpr (q.1 _ m x b),?_,?_,?_⟩
    · intro r n a b
      have m := (hc r).mp ((codes_binary z hc).mp a)
      obtain ⟨s,p,v⟩ := IU.SmallTests.BM.restrict_script (sm_zf z)
        ((sm_map z).mpr m) (z.omega_trans _ (nat_iff.mp b))
      obtain ⟨U,g⟩ := (sm_zf z).cylinder C s
      exact ⟨U,t _ _ ⟨_,_,sm_two z,nat_iff.mp b,p⟩ g,
        (word_cyl (n:=⟨n,nat_iff.mp b⟩) z hc ((sm_map z).mp p) m v).mpr g⟩
    · intro a m
      obtain ⟨v,p⟩ := (sm_zf z).diff C a
      exact ⟨v,q.2.2.1 _ _ m p,fun x => (p x).trans (and_congr (codes_binary z hc).symm Iff.rfl)⟩
    · intro g a
      have h := (code_sequence z).mp a
      obtain ⟨v,p⟩ := (sm_zf z).collect h.1
      exact ⟨v,q.2.2.2.2 _ _ h p,code_union.mpr p⟩

theorem same_borel (hc : maps B.toSets B.omega B.two C) :
    borel x ↔ IU.SmallTests.BorelSet x C B.omega := by
  constructor
  · exact fun h => ⟨fun _ t => (codes_binary z hc).mp (h.1 _ t),
      fun _ p => h.2 _ ((sigma_identity z hc).mpr p)⟩
  · exact fun h => ⟨fun _ t => (codes_binary z hc).mpr (h.1 _ t),
      fun _ p => h.2 _ ((sigma_identity z hc).mp p)⟩

theorem family_literal (hc : maps B.toSets B.omega B.two C) :
    IU.SmallTests.Borels (translatedFamily B) C B.omega :=
  fun x => ((translated_borel B).2 x).trans (same_borel z hc)

#print axioms sigma_identity
#print axioms same_borel
#print axioms family_literal
end IU874.Link
