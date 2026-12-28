import IU11121RowsRounded
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization IU11122

def GoodDigits (V : ZFCModel.{0}) (o f z : V.obj) :=
  MixedBits V o f z ∧ ∀ q, V.mem q o → RoundBits V o f z q

theorem digits_iff (lb : Leb V.toSets i b μ) (mf : V.Map f (V.app μ i) d) :
    GoodDigits V (V.app μ i) f z ↔ ∃ y, V.mem y i ∧ LegalValue V (V.app μ i) f z y := by
  have ho := lb.2.1.2.2.2.2.1
  have co := lb.2.1.2.2.1 _ lb.2.1.1.2.1
  have int := interval_full lb.1 lb.2.1
  constructor
  · rintro ⟨⟨⟨q,mq,nq⟩,⟨r,mr,yr⟩⟩,round⟩
    obtain ⟨y,hy⟩ := V.cut (V.app μ i) (push f (V.env z))
      (fun s => ¬ ∃ t, V.atPair (s 1) (s 0) t ∧ V.mem (s 2) t) (by sets16410)
    have h : LegalValue V (V.app μ i) f z y := hy
    have read := (legal_read mf).mp h
    have sub : V.sub y (V.app μ i) := fun _ m => ((read _).mp m).1
    refine ⟨_,(int _).mpr ⟨⟨?_,?_,?_⟩,?_,sub,?_⟩,h⟩
    · obtain ⟨t,mt,no⟩ := co.1
      exact ⟨_,mt,fun m => no (sub _ m)⟩
    · intro u mu
      obtain ⟨m,n⟩ := (read _).mp mu
      obtain ⟨v,mv,lt,k⟩ := ((round_read mf m).mp (round u m)).mp n
      exact ⟨((ho _).mp m).1,_,(read _).mpr ⟨mv,k⟩,lt⟩
    · intro u v pos mv lt
      obtain ⟨m,n⟩ := (read _).mp mv
      have k := co.2.2 _ _ pos m lt
      exact (read _).mpr ⟨k,((round_read mf k).mp (round _ k)).mpr ⟨_,m,lt,n⟩⟩
    · intro eq
      exact V.laws.empty_spec q (eq ▸ (read q).mpr ⟨mq,nq⟩)
    intro eq
    exact ((read _).mp (show V.mem r y by rwa [eq])).2 yr
  rintro ⟨y,my,h⟩
  have read := (legal_read mf).mp h
  obtain ⟨cy,ne,sub,lt⟩ := (int _).mp my
  obtain ⟨q,mq⟩ := inhabited_of_ne (V:=V) ne
  refine ⟨⟨⟨_,(read _).mp mq⟩,?_⟩,?_⟩
  · by_contra no
    exact lt (sub_eq (V:=V) sub fun r mr => (read _).mpr ⟨mr,fun m => no ⟨_,mr,m⟩⟩)
  intro t mt
  apply (round_read mf mt).mpr
  constructor
  · intro n
    obtain ⟨r,mr,h'⟩ := (cy.2.1 _ ((read _).mpr ⟨mt,n⟩)).2
    exact ⟨_,sub _ mr,h',((read _).mp mr).2⟩
  rintro ⟨r,mr,h',n⟩
  exact ((read _).mp (cy.2.2 _ _ ((ho _).mp mt).1 ((read _).mpr ⟨mr,n⟩) h')).2

theorem digits_observed (sig : Sigma V.toSets p d) (en : Enumerated V o)
    (mf : V.Map f o d) : Observed V p d (GoodDigits V o f) := by
  let R₀ : GroundRelation V := fun s q z => ∃ t, V.atPair (s 0) q t ∧ V.mem z t
  have d₀ : InternallyCodedRelation V R₀ := by
    intro idx q z
    unfold R₀
    sets16410
  have eq (q) (mq : V.mem q o) (z) : R₀ (V.env f) q z ↔ V.mem z (V.app f q) :=
    ⟨fun ⟨_,k,m⟩ => by rw [map_at mf k];exact m,fun m => ⟨_,(mf.2 _ mq).2,m⟩⟩
  have bits (q) (mq : V.mem q o) : Observed V p d (R₀ (V.env f) q) :=
    ⟨_,(mf.2 _ mq).1,fun z _ => (eq _ mq z).symm⟩
  have pos := obs_some sig en d₀ (V.env f) bits
  have neg := obs_some sig en (rel:=fun s q z => ¬ R₀ s q z)
    (fun idx q z => D.neg (d₀ idx q z)) (V.env f) fun _ m => obs_not sig (bits _ m)
  have mix : Observed V p d (MixedBits V o f) := by
    apply obs_congr (obs_and sig neg pos)
    intro z _
    exact and_congr (exists_congr fun q => and_congr_right fun m => not_congr (eq _ m _))
      (exists_congr fun q => and_congr_right fun m => eq _ m _)
  refine obs_and sig mix ?_
  let R : GroundRelation V := fun s q z => RoundBits V (s 0) (s 1) z q
  have dr : InternallyCodedRelation V R := by
    intro idx q z
    unfold R RoundBits
    repeat' first | apply dLt | apply D.iff | apply D.some | apply D.both | apply D.atPair |
      apply D.neg | apply D.atom
  refine obs_all sig en dr (push o (V.env f)) ?_
  intro q mq
  let S : GroundRelation V := fun s r z => RatLT V.toSets (s 0) r ∧ ¬ ∃ t,
    V.atPair (s 1) r t ∧ V.mem z t
  have ds : InternallyCodedRelation V S := by
    intro idx r z
    exact D.both (dLt V (idx 0) r) (D.neg (d₀ (fun _ => idx 1) r z))
  have some' := obs_some sig en ds (push q (V.env f))
    (fun r mr => obs_and sig (obs_const sig (RatLT V.toSets q r)) (obs_not sig (bits _ mr)))
  have bq := bits q mq
  apply obs_congr (obs_or sig (obs_and sig (obs_not sig bq) some')
    (obs_and sig bq (obs_not sig some')))
  intro z _
  change (¬ R₀ (V.env f) q z ∧ (∃ r, V.mem r o ∧ S (push q (V.env f)) r z) ∨
    R₀ (V.env f) q z ∧ ¬ (∃ r, V.mem r o ∧ S (push q (V.env f)) r z)) ↔
    (¬ R₀ (V.env f) q z ↔ ∃ r, V.mem r o ∧ S (push q (V.env f)) r z)
  have aux (P Q : Prop) : (¬ P ∧ Q ∨ P ∧ ¬ Q) ↔ (¬ P ↔ Q) := by
    by_cases h : P <;> simp [h]
  exact aux _ _

end
end IU11121.Spectra.FreshRows
