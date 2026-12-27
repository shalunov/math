import IU13B1RegularSmall
import IU13B1SmallForcing

/-! Every possibly new short function is bounded in the checked image
of an inaccessible. Values outside the filter are irrelevant. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G) {k : M.obj}

theorem bounded_upward (e : Inclusion M (extension A g)) (same : ∀ x, e.j x = check A g x)
    (h : Inaccessible M k) (small : Small M k A.carrier)
    (D : (extension A g).obj) (hd : (extension A g).mem D (e.j k))
    (f : (extension A g).obj) (m : (extension A g).Map f D (e.j k)) :
    ∃ b, (extension A g).mem b (e.j k) ∧
      ∀ i, (extension A g).mem i D → (extension A g).mem ((extension A g).app f i) b := by
  obtain ⟨d,v,rfl⟩ := (e.members _ _).mp hd
  obtain ⟨I,t,R,u⟩ := MeasureRows.rows A g f d k
  have sm : Small M k I :=
    small_product h.1.1 h.2.1 ⟨_,v,M.refl_bound _⟩ small t
  obtain ⟨S,s⟩ := M.relate I k (push R (M.env k))
    (fun a => (∃ y, M.mem y (a 3) ∧ M.atPair (a 2) (a 0) y) →
      M.atPair (a 2) (a 0) (a 1)) (by int16410)
  change M.Rel I k S (fun q b => (∃ y, M.mem y k ∧ M.atPair R q y) → M.atPair R q b) at s
  obtain ⟨w,mw,r⟩ := select s (fun q _ => by
    rcases Classical.em (∃ y, M.mem y k ∧ M.atPair R q y) with ⟨y,a,z⟩|n
    · exact ⟨y,a,fun _ => z⟩
    · exact ⟨_,h.2.1,fun a => (n a).elim⟩)
  obtain ⟨b,hb,l⟩ := small_bound h sm mw
  refine ⟨_,(e.mem _ _).mpr hb,?_⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp hz
  have v' := m.2 _ hz
  obtain ⟨y,hy,j⟩ := (e.members _ _).mp v'.1
  have p := v'.2
  rw [← j,same,same] at p
  obtain ⟨q,hq,tq⟩ := (u i hi y hy).mp p
  have a := (product_entry t i q).mpr ⟨hi,(A.valid _).mpr (g.valid q hq)⟩
  have y' := (u i hi _ (mw.2 _ a).1).mpr ⟨q,hq,r _ a ⟨y,hy,tq⟩⟩
  rw [← same,← same] at y'
  rw [map_at m y',e.mem]
  exact l _ a

end IU13B1.Large
