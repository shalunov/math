import IU13BTBasics

/-! Decode an indexed entry by all of its cylinder answers, using only
the actual serial real, the table of queries and the triple carrier. -/
noncomputable section
namespace IU13B.Search
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M}

namespace Expr
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A

def decode (n Q R i b : Tm) : Fm :=
  exm fun w => exm fun j => exm fun h =>
    both (equal b (op w (op j h)))
      (Ab n fun t => allm fun k => allm fun d => allm fun x =>
        implies (member (op t (op i (op k (op d x)))) Q)
          (equiv (member t R)
            (both (equal j k) (either (equal d (bound 0))
              (Eb h fun y => Tables.Syntax.fits d x y)))))

def entries : Formula :=
  (fun (n Q R C z : Tm) => Eb n fun i => exm fun b => exm fun a =>
    both (equal z (op i b)) (both (member (op a b) C) (decode n Q R i b)))
    (bound 1) (bound 2) (bound 3) (bound 4) (bound 5) 6

theorem entries_ok : entries.Scoped 6 := by decide

end Expr

def Decode (M R i b : Z) :=
  ∃ w ∈ M, ∃ j ∈ M, ∃ h ∈ M, b = pair w (pair j h) ∧
    ∀ t ∈ omegaSet, ∀ k ∈ M, ∀ d ∈ M, ∀ x ∈ M,
      pair t (pair i (pair k (pair d x))) ∈ questions →
        (t ∈ R ↔ j = k ∧ (d = digit 0 ∨ ∃ y ∈ h, Match d x y))

theorem decode_iff (P : InternalForcing M) (hq : questions ∈ M)
    (v : ℕ → Second) (i : ℕ) (b : Second) (mb : sndCode b ∈ M) :
    Decode M (tape (serial v)) (digit i) (sndCode b) ↔ b = v i := by
  have bit (k d x : ℕ) : idOf b.s = digit k ∧
      (width d = digit 0 ∨ ∃ y ∈ holds b.H, Match (width d) (tape (sample x)) y)
      ↔ bitTest b k d x := by
    unfold bitTest idOf
    rw [digit_inj.eq_iff]
    apply and_congr_right
    intro _
    apply or_congr
    · rw [width_eq,digit_inj.eq_iff]
    · constructor
      · rintro ⟨y,m,h⟩
        obtain ⟨z,rfl⟩ := mem_range.mp m
        exact ⟨_,z.property,(match_iff _ _ _).mp h⟩
      · rintro ⟨y,m,h⟩
        exact ⟨_,(holds_iff _ _).mpr m,(match_iff _ _ _).mpr h⟩
  constructor
  · rintro ⟨w,_,j,_,h,_,e,f⟩
    obtain ⟨rfl,g⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp g
    have agree (k d x : ℕ) : bitTest (v i) k d x ↔ bitTest b k d x := by
      obtain ⟨t,u⟩ := Numeric.split_surj ((i,k),d,x)
      have m := (question_iff t _).mpr rfl
      rw [u] at m
      obtain ⟨_,l⟩ := parts P (parts P (P.down hq m)).2
      obtain ⟨mk,r⟩ := parts P l
      obtain ⟨md,mx⟩ := parts P r
      have a := f _ (mem_omegaSet t) _ mk _ md _ mx m
      rw [mem_tape,serial_bit,u] at a
      exact a.trans (bit _ _ _)
    have l := number.injective ((agree (number (v i).s) 0 0).mp ⟨rfl,.inl rfl⟩).1
    have r : b.H = (v i).H := Finset.Subset.antisymm
      (detect fun k d x => (agree k d x).mpr) (detect fun k d x => (agree k d x).mp)
    exact (show ∀ c d : Second, c.s = d.s → c.H = d.H → c = d by
      rintro ⟨s,t⟩ ⟨u,w⟩ e g
      change s = u at e
      change t = w at g
      rw [e,g]) _ _ l r
  · intro e
    obtain ⟨mw,r⟩ := parts P mb
    obtain ⟨mj,mh⟩ := parts P r
    refine ⟨_,mw,_,mj,_,mh,rfl,?_⟩
    intro t ht k _ d _ x _ h
    obtain ⟨n,rfl⟩ := mem_range.mp ht
    have l := (question_iff n _).mp h
    rw [mem_tape,serial_bit]
    obtain ⟨g,u⟩ := pair_inj.mp l
    obtain ⟨rfl,z⟩ := pair_inj.mp u
    obtain ⟨rfl,rfl⟩ := pair_inj.mp z
    rw [← digit_inj g,← e]
    exact (bit _ _ _).symm

theorem entries_mem (s : Ground) (sep : Separates s.M) (rep : Replaces s.M)
    {S : Stock} (hc : carrier number S ∈ s.M) {a : Assignment} (ha : a ∈ S.A)
    {v : ℕ → Second} (cv : ∀ i, Dom a (v i)) (hv : tape (serial v) ∈ s.M) :
    seqCode (sndCode ∘ v) ∈ s.M := by
  have hq := questions_mem s sep rep
  have base := s.B.checkFragment s.P
  have box := base.prod s.U.omega_mem (base.sUnion (base.sUnion hc))
  have prm : Params s.M [carrier number S,tape (serial v),questions,omegaSet,digit 0] :=
    cons (cons (cons (cons (cons (by simp [Params]) (s.nat _)) s.U.omega_mem) hq) hv) hc
  have cut' : DecisionFormula.Separate s.M (prod omegaSet (sUnion (sUnion (carrier number S))))
      (fun z => ∃ i ∈ omegaSet, ∃ b ∈ s.M, ∃ u ∈ s.M,
        z = pair i b ∧ pair u b ∈ carrier number S ∧ Decode s.M (tape (serial v)) i b) :=
    cut s.P s.B sep _ prm _ Expr.entries_ok box
  obtain ⟨D,m,f⟩ := cut'
  have eq : seqCode (sndCode ∘ v) = D := by
    apply ZFSet.ext
    intro z
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := mem_range.mp h
      have y := @cpair S ⟨a,v i,cv i⟩ ha
      obtain ⟨l,r⟩ := parts s.P (s.P.down hc y)
      have k := pair_mem_prod.mpr ⟨mem_omegaSet i,snd_bound y⟩
      exact (f _ (s.P.down box k)).mpr ⟨k,_,mem_omegaSet i,_,r,_,l,rfl,y,
        (decode_iff s.P hq v i (v i) r).mpr rfl⟩
    · intro h
      obtain ⟨i,hi,b,mb,u,_,rfl,y,l⟩ := ((f _ (s.P.down m h)).mp h).2
      obtain ⟨n,rfl⟩ := mem_range.mp hi
      obtain ⟨p,e⟩ := mem_range.mp y
      have j : sndCode p.val.b = b := (pair_inj.mp e).2
      subst b
      exact (seqCode_iff _ _ _).mpr (congrArg sndCode ((decode_iff s.P hq v n _ mb).mp l))
  rwa [eq]

end IU13B.Search
