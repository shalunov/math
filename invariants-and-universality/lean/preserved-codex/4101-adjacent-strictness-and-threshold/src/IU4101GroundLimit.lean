import IU4101GroundRoster
import IU4102CanonicalLadderPlan
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101CodedForce.Ground
open IU4102 IU4103 IU4103.Form IU4102.Native
universe u
variable {V : Type u} [Membership V V]

/-- Each coordinate is settled at its own earlier rank. The ladder
domain may be either the rank itself or the internal naturals. -/
def Track (L i D K X p d : V) : Prop :=
  fam d (el D) ∧ ∀ n j u b Z : V, rel L i n j → val K n u → val d n b →
    val X j Z → rel Z u b p

def trackF (L i D K X p d : Nat) : IU4102.F :=
  both (rankFamF D d)
    (.all (.all (.all (.all (.all (.imp (relF (L+5) (i+5) 4 3)
      (.imp (valF (K+5) 4 2) (.imp (valF (d+5) 4 1)
        (.imp (valF (X+5) 3 0) (relF 0 2 1 (p+5)))))))))))

theorem trackS (s : Nat → V) (L i D K X p d : Nat) :
    sat (trackF L i D K X p d) s ↔
      Track (s L) (s i) (s D) (s K) (s X) (s p) (s d) := by
  simp only [trackF,Track,rankFamS,andS,valS,relS,sat,push]

variable {w a L i D K X P G p q d e : V}

theorem Track.down (h : Track L i D K X p d) (lad : ladder w a L)
    (hp : p ∈ P) (pq : Cone P G p q)
    (dn : ∀ j Z : V, j ∈ i → val X j Z →
      ∀ u b r t : V, r ∈ P → Cone P G r t → rel Z u b r → rel Z u b t) :
    Track L i D K X q d :=
  ⟨h.1,fun n j u b Z nj ku nb jz => dn j Z (ladderRankBelow lad nj) jz u b p q hp pq
    (h.2 n j u b Z nj ku nb jz)⟩

theorem Track.only (H : ZF V) (h : Track L i D K X p d) (k : Track L i D K X q e)
    (lad : ladder w a L) (ld : LadderDomainSet L i D) (gK : fam K (el D))
    (si : sub i a) (gX : fam X (el a)) (hp : p ∈ P) (pq : Cone P G p q)
    (co : ∀ j Z : V, j ∈ i → val X j Z → Coherent P G Z) : d = e := by
  refine graphValUnique H h.1 k.1 (fun n b => ?_)
  have agree (v z : V) (nv : val d n v) (nz : val e n z) : v = z := by
    have nd := (typed h.1 nv).1
    obtain ⟨j,nj⟩ := (ld n).mp nd
    obtain ⟨u,ku⟩ := total gK nd
    have ji := ladderRankBelow lad nj
    obtain ⟨Z,jz⟩ := total gX (si j ji)
    exact co j Z ji jz u p q v z hp pq (h.2 n j u v Z nj ku nv jz)
      (k.2 n j u z Z nj ku nz jz)
  constructor
  · intro nb
    obtain ⟨z,nz⟩ := total k.1 (typed h.1 nb).1
    exact (agree b z nb nz).symm ▸ nz
  · intro nb
    obtain ⟨v,nv⟩ := total h.1 (typed k.1 nb).1
    exact agree v b nv nb ▸ nv

/-- Replacement is applied to unique coordinate values, with no choice of
witnesses or external recursion along the model's ladder. -/
theorem paired_track (H : ZF V) {N Y R : V} (lad : ladder w a L)
    (ld : LadderDomainSet L i D) (gK : fam K (el D)) (gN : fam N (el D))
    (si : sub i a) (gX : fam X (el a)) (gY : fam Y (el a)) (fp : Frame P G) (hp : p ∈ P)
    (co : ∀ j Z : V, j ∈ i → val X j Z → Coherent P G Z)
    (step : ∀ n j u v Z W : V, rel L i n j → val K n u → val N n v →
      val X j Z → val Y j W → ∃ A b : V, val R j A ∧ b ∈ A ∧ rel Z u b p ∧ rel W v b q) :
    ∃ d : V, (fam d (el D) ∧ ∀ n j y : V, rel L i n j → val d n y →
      ∃ B : V, val R j B ∧ y ∈ B) ∧ Track L i D K X p d ∧ Track L i D N Y q d := by
  obtain ⟨d,gd,read⟩ := makeGraph (A := el D) (B := fun _ => True) H
    ⟨D,fun _ => Iff.rfl⟩
    (fun n b => ∃ j u Z : V, rel L i n j ∧ val K n u ∧ val X j Z ∧ rel Z u b p)
    (ex (both (pairF 1 2 0) (ex (ex (ex (both (relF 6 7 5 2)
      (both (valF 8 5 1) (both (valF 9 2 0) (relF 0 1 3 10)))))))))
    (push L (push i (push K (push X fun _ => p))))
    (by intros; simp only [exS,andS,pairS,relS,valS,push])
    (fun _ _ _ _ => trivial) (by
      intro n nd
      obtain ⟨j,nj⟩ := (ld n).mp nd
      obtain ⟨u,ku⟩ := total gK nd
      obtain ⟨v,nv⟩ := total gN nd
      have ji := ladderRankBelow lad nj
      obtain ⟨Z,jz⟩ := total gX (si j ji)
      obtain ⟨W,jw⟩ := total gY (si j ji)
      obtain ⟨_,b,_,_,xb,_⟩ := step n j u v Z W nj ku nv jz jw
      refine ⟨b,fun z => ⟨?_,fun ez => ⟨j,u,Z,nj,ku,jz,ez.symm ▸ xb⟩⟩⟩
      rintro ⟨j',u',Z',nj',ku',jz',y⟩
      have ej := ladderRankUnique lad nj' nj
      subst j'
      have eu := unique gK ku' ku
      have eZ := unique gX jz' jz
      subst u' Z'
      exact co j Z ji jz u p p z b hp (Cone.top fp hp) y xb)
  have result (n j b u v Z W : V) (nj : rel L i n j) (nb : val d n b)
      (ku : val K n u) (nv : val N n v) (jz : val X j Z) (jw : val Y j W) :
      (∃ A, val R j A ∧ b ∈ A) ∧ rel Z u b p ∧ rel W v b q := by
    obtain ⟨A,c,ja,ca,xc,yc⟩ := step n j u v Z W nj ku nv jz jw
    have nc := (read n c).mpr ⟨(ld n).mpr ⟨j,nj⟩,j,u,Z,nj,ku,jz,xc⟩
    have e' := unique gd nc nb
    subst c
    exact ⟨⟨A,ja,ca⟩,xc,yc⟩
  refine ⟨d,⟨gd,?_⟩,⟨gd,?_⟩,⟨gd,?_⟩⟩
  · intro n j b nj nb
    obtain ⟨u,ku⟩ := total gK (typed gd nb).1
    obtain ⟨v,nv⟩ := total gN (typed gd nb).1
    obtain ⟨Z,jz⟩ := total gX (si j (ladderRankBelow lad nj))
    obtain ⟨W,jw⟩ := total gY (si j (ladderRankBelow lad nj))
    exact (result n j b u v Z W nj nb ku nv jz jw).1
  · intro n j u b Z nj ku nb jz
    obtain ⟨v,nv⟩ := total gN (typed gd nb).1
    obtain ⟨W,jw⟩ := total gY (si j (ladderRankBelow lad nj))
    exact (result n j b u v Z W nj nb ku nv jz jw).2.1
  · intro n j v b W nj nv nb jw
    obtain ⟨u,ku⟩ := total gK (typed gd nb).1
    obtain ⟨Z,jz⟩ := total gX (si j (ladderRankBelow lad nj))
    exact (result n j b u v Z W nj nb ku nv jz jw).2.2

theorem track_matching {N Y : V} (ld : LadderDomainSet L i D)
    (left : Track L i D K X p d) (right : Track L i D N Y q d)
    {n j u v Z W : V} (nj : rel L i n j) (ku : val K n u) (nv : val N n v)
    (jz : val X j Z) (jw : val Y j W) :
    ∃ b : V, rel Z u b p ∧ rel W v b q := by
  obtain ⟨b,nb⟩ := total left.1 ((ld n).mpr ⟨j,nj⟩)
  exact ⟨b,left.2 n j u b Z nj ku nb jz,right.2 n j v b W nj nv nb jw⟩

end IU4101CodedForce.Ground
