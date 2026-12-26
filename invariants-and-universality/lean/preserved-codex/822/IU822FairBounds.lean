import IU822FairDefs

namespace IU822Internal.Fair
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb Code Budget MeasureLimits CodeChoice 
noncomputable section
universe u
variable {M : Type u} [L.Structure M]

def thick (U a b : M) : Prop :=
  ∃ C u v, mass C u v ∧ sub C U ∧ ratioLT a b u v

def reached (U a b : M) : Prop := zero a ∨ thick U a b

def downAt (X a b : M) : Prop := zero a ∨ strict X a b

end
end IU822Internal.Fair


namespace IU822Internal.Code
universe u
variable {α : Type} {M : Type u} [L.Structure M]
open Oracle StrategyCoding DiagProb Fair Budget MeasureLimits CodeChoice 

theorem dthick (U a b : α) :
    Expressible (M := M) (fun valuation => thick (valuation U) (valuation a) (valuation b)) :=
  dex (dex (dex (dand (dmass (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (dand (dsub (.inl (.inl (.inr ()))) (.inl (.inl (.inl U)))) (dratioLT (.inl (.inl (.inl a))) (.inl (.inl (.inl b))) (.inl (.inr ())) (.inr ()))))))

theorem dreached (U a b : α) :
    Expressible (M := M) (fun valuation => reached (valuation U) (valuation a) (valuation b)) :=
  dor (dzero a) (dthick U a b)

theorem ddownAt (X a b : α) :
    Expressible (M := M) (fun valuation => downAt (valuation X) (valuation a) (valuation b)) :=
  dor (dzero a) (dstrict X a b)

end IU822Internal.Code

namespace IU822Internal.Fair
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb Code Budget MeasureLimits CodeChoice 
noncomputable section
universe u
variable {M : Type u} [L.Structure M]

variable {h : M ⊨ zf}

theorem wt.coded {C : M} {q : Q h} (hm : wt C q) : ∃ p, banCode p C :=
  (mass.typed h hm).2.2

theorem wt.le_one {C : M} {q : Q h} (hm : wt C q) : q ≤ 1 := by
  change q.a * 1 ≤ 1 * q.b
  rw [mul_one,one_mul]
  exact (mass.typed h hm).2.1

theorem cap_iff {U : M} {q : Q h} :
    capQ U q ↔ ∀ C (x : Q h), wt C x → sub C U → x ≤ q := by
  constructor
  · intro hc C x hx hs
    exact Q.not_lt.mp fun hlt => hc C _ _ hx hs ((q.ratio_iff x).mpr hlt)
  · intro hc C u v hm hs hlt
    let x := ratOf h (mass.typed h hm).1
    exact (not_lt_of_ge (hc C x hm hs)) ((q.ratio_iff x).mp hlt)

theorem capQ.increase {U : M} {x y : Q h} (hc : capQ U x) (hle : x ≤ y) :
    capQ U y :=
  cap_iff.mpr fun C q hq hs => le_trans (cap_iff.mp hc C q hq hs) hle

theorem capQ.restrict {U V : M} {x : Q h} (hc : capQ U x) (hs : sub V U) :
    capQ V x :=
  cap_iff.mpr fun C q hq ht => cap_iff.mp hc C q hq fun r hr => hs r (ht r hr)

theorem cap_one (h : M ⊨ zf) (U : M) : capQ U (1 : Q h) :=
  cap_iff.mpr fun _ _ hm _ => hm.le_one

theorem coverQ.increase {X : M} {x y : Q h} (hc : coverQ X x) (hle : x ≤ y) :
    coverQ X y := by
  obtain ⟨U,hu,hs,hb⟩ := hc
  exact ⟨U,hu,hs,capQ.increase (show capQ U x from hb) hle⟩

theorem coverQ.restrict {X Y : M} {x : Q h} (hc : coverQ X x) (hs : sub Y X) :
    coverQ Y x := by
  obtain ⟨U,hu,ht,hb⟩ := hc
  exact ⟨U,hu,fun r hr => ht r (hs r hr),hb⟩

theorem cover_one (h : M ⊨ zf) {X : M} (hx : cantorSubset X) : coverQ X (1 : Q h) := by
  obtain ⟨C,hC⟩ := zf_binaryCarrier h
  obtain ⟨o,ho⟩ := zf_empty h
  have hc : openCantor C := ⟨fun r hr => (hC r).mp hr,
    fun _ _ => ⟨o,zero.nat h ho,fun x hx _ => (hC x).mpr hx⟩⟩
  exact ⟨C,hc,fun r hr => (hC r).mpr (hx r hr),cap_one h C⟩

theorem below_iff {X : M} {x : Q h} :
    below X x ↔ ∃ y : Q h, x < y ∧ ¬coverQ X y := by
  constructor
  · rintro ⟨c,d,hf,hlt,hc⟩
    exact ⟨ratOf h hf,(x.ratio_iff (ratOf h hf)).mp hlt,hc⟩
  · rintro ⟨y,hy,hc⟩
    exact ⟨_,_,y.frac,(x.ratio_iff y).mpr hy,hc⟩

theorem below.mono {X Y : M} {x : Q h} (hb : below X x) (hs : sub X Y) : below Y x := by
  obtain ⟨y,hy,hc⟩ := below_iff.mp hb
  exact below_iff.mpr ⟨y,hy,fun hcov => hc (hcov.restrict hs)⟩

theorem below.down {X : M} {x y : Q h} (hb : below X y) (hle : x ≤ y) : below X x := by
  obtain ⟨z,hz,hc⟩ := below_iff.mp hb
  exact below_iff.mpr ⟨z,lt_of_le_of_lt hle hz,hc⟩

theorem below.not_cover {X : M} {x : Q h} (hb : below X x) : ¬coverQ X x := by
  obtain ⟨y,hy,hc⟩ := below_iff.mp hb
  exact fun hx => hc (hx.increase hy.le)

end
end IU822Internal.Fair
