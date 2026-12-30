import IU13BNativeRule5DeriveHeight

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}


open IU13B1.Large.Emb IU13B1.RankClock.Critical

def derivedCompare (V : ZFCModel.{0}) (eq : Bool) (u v : V.obj) :=
  if eq then u = v else V.mem u v

def derivedRelation (V : ZFCModel.{0}) (eq : Bool) (f g a b : V.obj) : Prop :=
  ∃ u v, V.atPair f a u ∧ V.atPair g b v ∧ derivedCompare V eq u v

private def CompareIn (V : ZFCModel.{0}) (eq : Bool) (X f g B : V.obj) :=
  ∀ o, V.mem o X → (∀ t, V.mem t X → ¬ V.mem t o) →
  ∀ i, V.mem i X → IsPair V X o o i →
  ∀ a, V.mem a X → ∀ b, V.mem b X →
  ∀ p, V.mem p X → DeriveOrdered V X p o a →
  ∀ q, V.mem q X → DeriveOrdered V X q i b →
  ∀ z, V.mem z X → IsPair V X p q z →
    (V.mem z B ↔ ∃ u, V.mem u X ∧ ∃ v, V.mem v X ∧
      DeriveEdge V X f a u ∧ DeriveEdge V X g b v ∧ derivedCompare V eq u v)

private theorem compare_test (V : ZFCModel.{0}) (eq : Bool) :
    Adm V (fun X t => CompareIn V eq X (t 0) (t 1) (t 2)) := by
  have l := derive_edge_adm V 0 5 7 (by decide) (by decide) (by decide)
  have r := derive_edge_adm V 1 6 8 (by decide) (by decide) (by decide)
  have cmp : Adm V (fun _ t => derivedCompare V eq (t 7) (t 8)) := by
    cases eq
    · exact Emb.member V 7 8
    · exact Emb.equal V 7 8
  have last := (Emb.member V 9 2).iff (((l.and (r.and cmp)).some 8).some 7)
  have z := ((derive_pair_adm V 9 7 8 (by decide) (by decide) (by decide)).imp last).all 9
  have q := ((derive_ordered_adm V 8 4 6 (by decide) (by decide) (by decide)).imp z).all 8
  have p := ((derive_ordered_adm V 7 3 5 (by decide) (by decide) (by decide)).imp q).all 7
  have one := ((derive_pair_adm V 4 3 3 (by decide) (by decide) (by decide)).imp
    ((p.all 6).all 5)).all 4
  exact (((Emb.member V 4 3).neg.all 4).imp one).all 3

theorem derive_compare_transfer {X Y j f g B a b : V.obj} {eq : Bool}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (fx : V.mem f X) (gx : V.mem g X) (bx : V.mem B X)
    (read : ∀ x y, V.mem (binarySeed V x y) B ↔ derivedRelation V eq f g x y)
    (sy : V.mem (binarySeed V a b) Y) :
    V.mem (binarySeed V a b) (V.app j B) ↔
      derivedRelation V eq (V.app j f) (V.app j g) a b := by
  have src : CompareIn V eq X f g B := by
    intro o ox oe i ix ip x xx y yx p px po q qx qi z zx zp
    have io := (isPair_iff tx ox ox ix).mp ip
    rw [(derive_empty_iff tx ox).mp oe,← one_pair] at io
    rw [(isPair_iff tx px qx zx).mp zp,(derive_ordered_iff tx px ox xx).mp po,
      (derive_ordered_iff tx qx ix yx).mp qi,(derive_empty_iff tx ox).mp oe,io]
    refine (read x y).trans ⟨?_,?_⟩
    · rintro ⟨u,v,fu,gv,r⟩
      have ux := derived_edge_mem tx fx fu
      have vx := derived_edge_mem tx gx gv
      exact ⟨u,ux,v,vx,(derive_edge_iff tx fx xx ux).mpr fu,(derive_edge_iff tx gx yx vx).mpr gv,r⟩
    · rintro ⟨u,ux,v,vx,fu,gv,r⟩
      exact ⟨u,v,(derive_edge_iff tx fx xx ux).mp fu,(derive_edge_iff tx gx yx vx).mp gv,r⟩
  have tgt := (e.transfer3 (compare_test V eq) fx gx bx).mp src
  have py := ty _ sy (V.ordered V.empty a) (binary_entries V a b).1
  have qy := ty _ sy (V.ordered V.one b) (binary_entries V a b).2
  have ay := derived_edge_mem ty sy (binary_entries V a b).1
  have by' := derived_edge_mem ty sy (binary_entries V a b).2
  have left := ty _ qy (V.pair V.one V.one) ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have one := ty _ left V.one ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have zero := ty _ one _ (at_top V V.empty)
  have q := tgt _ zero ((derive_empty_iff ty zero).mpr rfl) _ one
    ((isPair_iff ty zero zero one).mpr (one_pair V)) _ ay _ by'
    _ py ((derive_ordered_iff ty py zero ay).mpr rfl)
    _ qy ((derive_ordered_iff ty qy one by').mpr rfl)
    _ sy ((isPair_iff ty py qy sy).mpr rfl)
  have fy := (e.1.2 _ fx).1
  have gy := (e.1.2 _ gx).1
  refine q.trans ⟨?_,?_⟩
  · rintro ⟨u,uy,v,vy,fu,gv,r⟩
    exact ⟨u,v,(derive_edge_iff ty fy ay uy).mp fu,(derive_edge_iff ty gy by' vy).mp gv,r⟩
  · rintro ⟨u,v,fu,gv,r⟩
    have uy := derived_edge_mem ty fy fu
    have vy := derived_edge_mem ty gy gv
    exact ⟨u,uy,v,vy,(derive_edge_iff ty fy ay uy).mpr fu,(derive_edge_iff ty gy by' vy).mpr gv,r⟩

end IU13B1.RankClock.Rule5
