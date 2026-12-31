import Directed.Fresh
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Design
variable {d : Design M} {s₀ : Seed M}

theorem same_indices (ad : AD M) (d : Design M) (s : Seed M) (X W : Real M) :
    AE (fun Y => ∀ i,
      (TLe (leftAt s i) (join X Y) ↔ TLe (leftAt s i) X) ∧
      (TLe (d.rightAt s i) (join W Y) ↔ TLe (d.rightAt s i) W)) := by
  apply all_fair ad
  · intro Γ A i y a b
    let l := (RV.const s.base).join (permD (RV.const s.label) (RV.const s.chart) a)
    let r := (RV.const s.base).join (permD (RV.const s.label) (RV.const (d.right s)) a)
    let t := RV.const (A:=A) X
    let u := RV.const (A:=A) W
    exact ((D.TLe l (t.join b)).iff (D.TLe l t)).and ((D.TLe r (u.join b)).iff (D.TLe r u))
  exact fun _ => (fresh_le ad _ _).both (fresh_le ad _ _)

theorem same_label_test (l : degree R = degree Z) (d : Design M) (P X W : Real M) (s : Seed M) :
    Tagged d P R X W s ↔ Tagged d P Z X W s := by
  obtain ⟨u,v⟩ := (degree_eq _ _).mp l
  constructor
  · exact fun t j b p => Iff.trans
      ⟨spec_mono v (TLe.refl X) (TLe.refl W),spec_mono u (TLe.refl X) (TLe.refl W)⟩ (t j b p)
  exact fun t j b p => Iff.trans
    ⟨spec_mono u (TLe.refl X) (TLe.refl W),spec_mono v (TLe.refl X) (TLe.refl W)⟩ (t j b p)

theorem same_checks (ad : AD M) (d : Design M) (e : Edge J C (join P R) X W)
    (a : StableLabel J X) (b : StableLabel J W) :
    AE (fun Y => ∀ s i j, d.CheckAt J P C (join X Y) (join W Y) s i j ↔
      d.CheckAt J P C X W s i j) := by
  let L := fun s => Tagged d P (join P R) X W s
  have u : AE (fun Y => ∀ s, L s → ∀ i,
      (TLe (leftAt s i) (join X Y) ↔ TLe (leftAt s i) X) ∧
      (TLe (d.rightAt s i) (join W Y) ↔ TLe (d.rightAt s i) W)) := by
    by_cases z : ∃ s, L s
    · obtain ⟨s,t⟩ := z
      apply (same_indices ad d s X W).mono
      intro Y h s' w
      have y := Tagged.rigid t w (TLe.refl _) (TLe.refl _) (TLe.refl _)
      rwa [← y]
    exact certain fun _ s w => (z ⟨s,w⟩).elim
  apply (((e.fresh ad a b).both (spectrum_fresh ad P (join P R) X W)).both u).mono
  rintro Y ⟨⟨g,z⟩,w⟩ s i j
  have t : Tagged d P (join P R) (join X Y) (join W Y) s ↔ L s :=
    ⟨fun v j b u => (z _ _).symm.trans (v j b u),fun v j b u => (z _ _).trans (v j b u)⟩
  constructor
  · rintro ⟨o,f,y,x,v⟩
    have h := f.1.2.1.symm.trans g.1.2.1
    have p := t.mp ((same_label_test h d P _ _ s).mp y)
    have c : Edge J C (join P (d.root s)) X W :=
      ⟨⟨e.1.1,e.1.2.1.trans h.symm,(join_eq_degree rfl h).trans e.1.2.2⟩,
        ⟨e.2.1.1,e.2.1.2.1.trans h.symm,(join_eq_degree rfl h).trans e.2.1.2.2⟩,e.2.2⟩
    exact ⟨o,c,(same_label_test h d P _ _ s).mpr p,(w s p i).1.mp x,(w s p j).2.mp v⟩
  rintro ⟨o,f,y,x,v⟩
  have h := f.1.2.1.symm.trans e.1.2.1
  have p := t.mpr ((same_label_test h d P _ _ s).mp y)
  have c : Edge J C (join P (d.root s)) (join X Y) (join W Y) :=
    ⟨⟨g.1.1,g.1.2.1.trans h.symm,(join_eq_degree rfl h).trans g.1.2.2⟩,
      ⟨g.2.1.1,g.2.1.2.1.trans h.symm,(join_eq_degree rfl h).trans g.2.1.2.2⟩,g.2.2⟩
  exact ⟨o,c,(same_label_test h d P _ _ s).mpr p,x.trans (join_l _ _),v.trans (join_l _ _)⟩

/-- Persistence of the whole partial record. An undefined decoder
also remains undefined. Candidates are pinned using the old spectrum
before the countable comparison of indices is invoked. -/
theorem persists (d : Design M) (ad : AD M) (h : High J P C)
    (e : Edge J C (join P R) X W) (a : StableLabel J X) (b : StableLabel J W) :
    AE (fun Y => Edge J C (join P R) (join X Y) (join W Y) ∧
      d.decode J P C (join X Y) (join W Y) = d.decode J P C X W) := by
  apply ((e.fresh ad a b).both (same_checks ad d e a b)).mono
  rintro Y ⟨v,c⟩
  refine ⟨v,?_⟩
  cases t : d.decode J P C X W with
  | some L =>
    obtain ⟨s,i,j,r,q⟩ := (decode_spec h).mp t
    exact (decode_spec h).mpr ⟨s,i,j,(c _ _ _).mpr r,q⟩
  | none =>
    apply decode_none.mpr
    rintro ⟨s,i,j,r⟩
    exact (decode_none.mp t) ⟨s,i,j,(c _ _ _).mp r⟩
end Design

end Directed
