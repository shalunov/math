import IU13BRealIndex

/-! Construct the real code in the same ground as the enumeration.
The stored bits determine the full enumeration, including the actual
finite sets of old points. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}

namespace Form
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E

def answer : Formula :=
  (fun (q f e n : Tm) => exm fun i => exm fun k => exm fun d => exm fun x =>
    exm fun w => exm fun h =>
      both (member (op n (op i (op k (op d x)))) q)
        (both (member (op i (op w (op k h))) f)
          (either (equal d e) (Eb h fun y => Tables.Syntax.fits d x y))))
    (bound 0) (bound 1) (bound 2) (bound 3) 4
theorem answer_ok : answer.Scoped 4 := by decide
end Form

def Answer (M f n : Z) :=
  ∃ i ∈ M, ∃ k ∈ M, ∃ d ∈ M, ∃ x ∈ M, ∃ w ∈ M, ∃ h ∈ M,
    pair n (pair i (pair k (pair d x))) ∈ questions ∧
    pair i (pair w (pair k h)) ∈ f ∧ (d = digit 0 ∨ ∃ y ∈ h, Match d x y)

theorem answer_iff (P : InternalForcing M) (hq : questions ∈ M)
    (v : ℕ → Second) (hf : seqCode (sndCode ∘ v) ∈ M) (n : ℕ) :
    Answer M (seqCode (sndCode ∘ v)) (digit n) ↔ serial v n = true := by
  rw [serial_bit]
  have spec := question_iff n
  generalize Numeric.split n = a at spec ⊢
  obtain ⟨⟨i,k⟩,d,x⟩ := a
  change (∀ z, pair (digit n) z ∈ questions ↔
    z = pair (digit i) (pair (digit k) (pair (width d) (tape (sample x))))) at spec
  constructor
  · rintro ⟨a,_,b,_,c,_,z,_,w,_,h,_,p,q,r⟩
    obtain ⟨rfl,u⟩ := pair_inj.mp ((spec _).mp p)
    obtain ⟨rfl,t⟩ := pair_inj.mp u
    obtain ⟨rfl,rfl⟩ := pair_inj.mp t
    have l := (seqCode_iff _ _ _).mp q
    obtain ⟨m,e⟩ := pair_inj.mp (pair_inj.mp l).2
    refine ⟨(digit_inj m).symm,?_⟩
    rcases r with r|⟨y,m,j⟩
    · rw [width_eq] at r
      exact .inl (digit_inj r)
    · rw [e] at m
      obtain ⟨y,rfl⟩ := mem_range.mp m
      exact .inr ⟨_,y.property,(match_iff _ _ _).mp j⟩
  · rintro ⟨s,t⟩
    have p := (spec _).mpr rfl
    have q := (seqCode_iff (sndCode ∘ v) i _).mpr rfl
    have e : idOf (v i).s = digit k := congrArg digit s
    change pair (digit i) (pair (width (v i).s.len)
      (pair (idOf (v i).s) (holds (v i).H))) ∈ _ at q
    rw [e] at q
    obtain ⟨mi,m⟩ := parts P (parts P (P.down hq p)).2
    obtain ⟨mk,m'⟩ := parts P m
    obtain ⟨md,mx⟩ := parts P m'
    obtain ⟨mw,mh⟩ := parts P (parts P (P.down hf q)).2
    refine ⟨_,mi,_,mk,_,md,_,mx,_,mw,_,(parts P mh).2,p,q,?_⟩
    rcases t with z|⟨y,h,l⟩
    · exact .inl ((width_eq d).trans (congrArg digit z))
    · exact .inr ⟨_,(holds_iff _ _).mpr h,(match_iff _ _ _).mpr l⟩

theorem serial_mem (s : Ground) (sep : Separates s.M) (rep : Replaces s.M)
    {v : ℕ → Second} (hf : seqCode (sndCode ∘ v) ∈ s.M) : tape (serial v) ∈ s.M := by
  have hq := questions_mem s sep rep
  have cv : Params s.M [digit 0,seqCode (sndCode ∘ v),questions] :=
    cons (cons (cons (by simp [Params]) hq) hf) (s.nat 0)
  have cut' : DecisionFormula.Separate s.M omegaSet (Answer s.M (seqCode (sndCode ∘ v))) :=
    cut s.P s.B sep _ cv _ Form.answer_ok s.U.omega_mem
  obtain ⟨D,hd,d⟩ := cut'
  have e : tape (serial v) = D := by
    apply ZFSet.ext
    intro z
    constructor
    · intro m
      obtain ⟨i,rfl⟩ := mem_range.mp m
      exact (d _ (s.nat i.val)).mpr ⟨mem_omegaSet i.val,(answer_iff s.P hq v hf _).mpr i.property⟩
    · intro m
      obtain ⟨j,k⟩ := (d _ (s.P.down hd m)).mp m
      obtain ⟨n,rfl⟩ := mem_range.mp j
      exact mem_range.mpr ⟨⟨n,(answer_iff s.P hq v hf n).mp k⟩,rfl⟩
  rwa [e]

end IU13B.Factor
