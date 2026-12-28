import IU4101InternalGroundHierarchy
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form IU4102.Native
universe u
variable {V : Type u} [Membership V V]

/-- The types needed by the actual streams. Below the cut these will
be full carriers. At the cut any nonempty subfamily is allowed. -/
structure RichBanks (w I L B : V) : Prop where
  table : fam B (el I)
  base : ∀ i C, val B i C → void i → ∀ x, x ∈ C → sub x w
  successor : ∀ i j C K, val B i C → succ j i → val B j K → ∀ x, x ∈ C → sub x K
  paths : ∀ i C, val B i C → lim i → ∀ b, b ∈ C → GroundProductPoint L i B w b

def CutBank (c I G S B : V) : Prop :=
  fam B (el I) ∧ ∀ i C, val B i C ↔ (i ∈ c ∧ val G i C) ∨ (i = c ∧ C = S)

def cutBankF (c I G S B : Nat) : IU4102.F :=
  both (rankFamF I B) (.all (.all (iffF (valF (B+2) 1 0)
    (alt (both (.mem 1 (c+2)) (valF (G+2) 1 0)) (both (.eq 1 (c+2)) (.eq 0 (S+2)))))))

theorem cutBankS (s : Nat → V) (c I G S B : Nat) :
    sat (cutBankF c I G S B) s ↔ CutBank (s c) (s I) (s G) (s S) (s B) := by
  simp only [cutBankF,CutBank,rankFamS,sat,andS,orS,iffS,valS,push]

theorem cut_bank_exists (H : ZF V) {a c I G : V} (ha : ord a)
    (ca : c ∈ a) (sc : succ c I) (gg : fam G (el a)) (S : V) :
    ∃ B, ∀ B', CutBank c I G S B' ↔ B' = B := by
  obtain ⟨B,bg,read⟩ := makeGraph (A := el I) (B := fun _ => True) H
    ⟨I,fun _ => Iff.rfl⟩ (fun i C => (i ∈ c ∧ val G i C) ∨ (i = c ∧ C = S))
    (ex (both (pairF 1 2 0) (alt (both (.mem 2 3) (valF 4 2 0)) (both (.eq 2 3) (.eq 0 5)))))
    (push c (push G fun _ => S))
    (by intros; simp only [exS,andS,orS,pairS,sat,valS,push]) (fun _ _ _ _ => trivial) (by
      intro i ii
      rcases (sc i).mp ii with ic|rfl
      · obtain ⟨C,iC⟩ := total gg (ha.1 c ca i ic)
        exact ⟨C,fun Y => ⟨fun h => h.elim (fun t => unique gg t.2 iC)
          (fun t => (irr H c (t.1 ▸ ic)).elim),fun e => .inl ⟨ic,e.symm ▸ iC⟩⟩⟩
      · exact ⟨S,fun Y => ⟨fun h => h.elim (fun t => (irr H _ t.1).elim) And.right,
          fun e => .inr ⟨rfl,e⟩⟩⟩)
  have cut : CutBank c I G S B := ⟨bg,fun i C => (read i C).trans
    ⟨And.right,fun h => ⟨(sc i).mpr (h.elim (fun t => .inl t.1) (fun t => .inr t.1)),h⟩⟩⟩
  exact ⟨B,fun B' => ⟨fun h => graphValUnique H h.1 bg
    (fun i C => (h.2 i C).trans (cut.2 i C).symm),fun e => e.symm ▸ cut⟩⟩

theorem CutBank.top {c I G S B : V} (cut : CutBank c I G S B) :
    val B c S := (cut.2 c S).mpr (.inr ⟨rfl,rfl⟩)

theorem CutBank.below (H : ZF V) {c I G S B j K : V}
    (cut : CutBank c I G S B) (jc : j ∈ c) :
    val B j K ↔ val G j K := by
  refine ⟨fun v => ?_,fun v => (cut.2 j K).mpr (.inl ⟨jc,v⟩)⟩
  rcases (cut.2 j K).mp v with ⟨_,vj⟩|⟨rfl,_⟩
  · exact vj
  · exact (irr H _ jc).elim

theorem CutBank.full {c I G S B i C K : V}
    (cut : CutBank c I G S B) (gc : val G c K)
    (bound : sub S K) (bc : val B i C) : ∃ A, val G i A ∧ sub C A := by
  rcases (cut.2 i C).mp bc with ⟨_,gi⟩|⟨rfl,rfl⟩
  · exact ⟨C,gi,fun _ h => h⟩
  · exact ⟨K,gc,bound⟩

theorem CutBank.live {c I G S B : V}
    (cut : CutBank c I G S B) (live : ∀ i C, val G i C → ¬ void C)
    (populated : ¬ void S) : ∀ i C, val B i C → ¬ void C := by
  intro i C v
  rcases (cut.2 i C).mp v with ⟨_,gi⟩|⟨_,rfl⟩
  · exact live i C gi
  · exact populated

theorem CutBank.earlier {a c I G S B i C j : V}
    (cut : CutBank c I G S B) (ha : ord a) (ca : c ∈ a)
    (bc : val B i C) (ji : j ∈ i) : j ∈ c := by
  rcases (cut.2 i C).mp bc with ⟨ic,_⟩|⟨rfl,_⟩
  · exact (ordMember ha ca).1 i ic j ji
  · exact ji

/-- Restricting the last roster changes none of the preceding power
sets and none of the earlier cofinal products. -/
theorem CutBank.rich (H : ZF V) {w a L c I G S B K : V}
    (ha : ord a) (space : SpacedLadders w a L)
    (gg : fam G (el a))
    (steps : ∀ i C, val G i C → ∃ R, past G i R ∧ GroundHierarchyStep w L i R C)
    (cut : CutBank c I G S B) (gc : val G c K) (bound : sub S K) :
    RichBanks w I L B := by
  have ca := (typed gg gc).1
  refine ⟨cut.1,?_,?_,?_⟩
  · intro i C bc z x xC
    obtain ⟨A,ga,subA⟩ := cut.full gc bound bc
    obtain ⟨R,_,step⟩ := steps i A ga
    rcases step with ⟨_,p⟩|⟨j,_,sj,_⟩|⟨l,_⟩
    · exact (p x).mp (subA x xC)
    · exact (z j (succMem sj)).elim
    · exact (l.1 z).elim
  · intro i j C D bc sj bd x xC
    obtain ⟨A,ga,subA⟩ := cut.full gc bound bc
    obtain ⟨R,pr,step⟩ := steps i A ga
    rcases step with ⟨z,_⟩|⟨k,Y,sk,ky,p⟩|⟨l,_⟩
    · exact (z j (succMem sj)).elim
    · have kj := predEq H sk sj
      subst k
      have jd := (cut.below H (cut.earlier ha ca bc (succMem sj))).mp bd
      have yd := unique gg ((valPast pr).mp ky).2 jd
      exact yd ▸ (p x).mp (subA x xC)
    · exact (l.2 ⟨j,sj⟩).elim
  · intro i C bc l b bC
    obtain ⟨A,ga,subA⟩ := cut.full gc bound bc
    obtain ⟨R,pr,step⟩ := steps i A ga
    rcases step with ⟨z,_⟩|⟨j,_,sj,_⟩|⟨_,D,ld,p⟩
    · exact (l.1 z).elim
    · exact (l.2 ⟨j,sj⟩).elim
    have dw := ext H (fun n => (ld n).trans (space.omegaSlots i (typed gg ga).1 l n))
    subst D
    have h := (p b).mp (subA b bC)
    refine ⟨h.1,?_⟩
    intro n j y nj ny
    obtain ⟨Y,jY,yy⟩ := h.2 n j y nj ny
    obtain ⟨ji,jg⟩ := (valPast pr).mp jY
    exact ⟨Y,(cut.below H (cut.earlier ha ca bc ji)).mpr jg,yy⟩

end IU4101InternalCollapse
