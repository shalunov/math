import RR.ModelFiniteEvidence
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Representation
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {X U r : Real M} {k n m b v s w i : N M} {p : Op M}
variable {P : Real M → Prop}

theorem hits_iff (p : Op M) (X r : Real M) (i : N M) :
    Hits p (data X r) i ↔ ∃ n, Brief p X i n r := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨m,u⟩ := finite_bound (f:=look (p.need (cp i z))) (graph_exists (by fw)) (lo (p.need (cp i z)))
    exact ⟨S m,z,h,fun _ y => ltS.mpr (u _ y)⟩
  exact fun ⟨_,z,h,_⟩ => ⟨z,h⟩

theorem brief_bound (y : Region M P) (l : Local m P)
    (h : ∀ r, P r → Hits p (data X r) i) :
    ∃ n, ∀ r, P r → Brief p X i n r := by
  let w := (Num.norm (V.root M)).hi
  obtain ⟨U,u⟩ := mark_set (fun _ v => lo v = m ∧ P (sample v))
    ((w.lo.eq (Num.const _)).and (y (sampleD w)))
  obtain ⟨W,o⟩ := mark_set (fun _ v => Brief p X i (lo v) (sample v))
    (briefD p X i w.lo (sampleD w))
  have e (r) : stage U 0 m r ↔ P r := by
    constructor
    · rintro ⟨v,_,a,g⟩
      obtain ⟨q,s⟩ := (u _ _).mp a
      apply l _ _ _ s
      rw [← q]
      exact fun j z => (sample_mem v _ z).trans (g _ z).symm
    intro s
    have t : lo (Cyl r m) = m := by rw [Cyl,lo_tab]
    exact ⟨_,.inl t,(u _ _).mpr ⟨t,l _ _ (agreeCyl (sample_mem _)) s⟩,own r m⟩
  have v (r) (a : stage U 0 m r) : OpenAt W 0 r := by
    obtain ⟨n,b⟩ := (hits_iff _ _ _ _).mp (h r ((e _).mp a))
    refine ⟨_,(o _ _).mpr ?_,own r n⟩
    have t : lo (Cyl r n) = n := by rw [Cyl,lo_tab]
    rw [t]
    exact brief_transfer b (refl _) (agreeCyl (sample_mem _))
  obtain ⟨n,a⟩ := finite_cover v
  refine ⟨n,fun r s => ?_⟩
  obtain ⟨v,d,c,q⟩ := a _ ((e _).mpr s)
  exact brief_transfer ((o _ _).mp c) d (fun j z => (sample_mem v _ z).trans (q _ z).symm)

def Counted (p : Op M) (m t n w i A y : N M) :=
  Level n y ∧ Mask t (Cyl (sample y) m) ∧ localRule p n w i y (look A y)

theorem counted_level (p : Op M) (m t n w i A : N M) :
    ∀ y, Counted p m t n w i A y → Level n y := fun _ a => a.1

theorem counted_sound {t A : N M}
    (u : ∀ r, Mask t (Cyl r m) ↔ stage U 0 m r)
    (l : m ≤ n) (a : Shows w X)
    (d : stretch b n ≤ plus (stretch (count (Counted p m t n w i A)) k) (pow n)) :
    VisibleMass U m k b (fun r => Hits p (data X r) i) := by
  let Q := fun r => stage U 0 m r ∧ Brief p X i n r
  have y : Region M Q := fun r => (stageR U 0 m r).and (briefD p X i (Num.const n) r)
  have z : Local n Q := fun r s e g =>
    ⟨stageL U 0 m r s (e.mono l) g.1,brief_transfer g.2 (refl _) e⟩
  have x : LocalPred M (Counted p m t n w i A) := by
    intro Γ H j b
    exact (levelD (Num.const n) b).and
      ((maskD (Num.const _) (cylD (sampleD b) (Num.const _))).and
        ((localPC p (kon n) (kon w) (kon i) ident ((kon A).look ident)).localPred b))
  refine ⟨n,Q,y,z,fun r h => ⟨h.1,(hits_iff _ _ _ _).mpr ⟨n,h.2⟩⟩,?_⟩
  apply ll d
  apply monoL
  apply stretch_mono
  apply (finite_level x (counted_level _ _ _ _ _ _ _)).subset (size_card y n)
  rintro v ⟨g,f,h,t⟩
  exact ⟨_,(level_iff _ _).mp g,(u _).mp f,_,⟨h,fun j l =>
    evidence_sound a _ _ (t j l).2⟩,fun j l => (t j l).1⟩

end RR.Internal.Representation
