import IU4101GroundBits
import IU4101GroundLimit
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101CodedForce.Ground
open IU4102 IU4103 IU4103.Form IU4102.Native
universe u
variable {V : Type u} [Membership V V]

/-- K lists the children of a physical address. B lists the carriers of
the hierarchy of ground invariants. X contains the earlier tables. -/
def Rule (w L P G T K i X x p d : V) : Prop :=
  (void i ∧ Leaf P G w T x p d) ∨
  (∃ j Z k S : V, succ j i ∧ val X j Z ∧ val K x k ∧ RangeSet k S ∧ Roster P G S Z p d) ∨
  (lim i ∧ ∃ k : V, val K x k ∧ Track L i w k X p d)

def ruleF (w L P G T K i X x p d : Nat) : IU4102.F :=
  alt (both (voidF i) (leafF P G w T x p d))
    (alt (ex (ex (ex (ex (both (succF 3 (i+4)) (both (valF (X+4) 3 2)
      (both (valF (K+4) (x+4) 1) (both (rangeSetF 1 0)
        (rosterF (P+4) (G+4) 0 2 (p+4) (d+4))))))))))
      (both (limF i) (ex (both (valF (K+1) (x+1) 0)
        (trackF (L+1) (i+1) (w+1) 0 (X+1) (p+1) (d+1))))))

theorem ruleS (s : Nat → V) (w L P G T K i X x p d : Nat) :
    sat (ruleF w L P G T K i X x p d) s ↔
      Rule (s w) (s L) (s P) (s G) (s T) (s K) (s i) (s X) (s x) (s p) (s d) := by
  simp only [ruleF,Rule,orS,andS,exS,leafS,voidS,succS,valS,rangeSetS,rosterS,limS,trackS,push]

def Section (w L P G T K B i X x U : V) : Prop :=
  ∀ z : V, z ∈ U ↔ ∃ d p : V, row B i d ∧ p ∈ P ∧ pair z d p ∧ Rule w L P G T K i X x p d

def sectionF (w L P G T K B i X x U : Nat) : IU4102.F :=
  .all (iffF (.mem 0 (U+1)) (ex (ex (both (rowF (B+3) (i+3) 1)
    (both (.mem 0 (P+3)) (both (pairF 2 1 0)
      (ruleF (w+3) (L+3) (P+3) (G+3) (T+3) (K+3) (i+3) (X+3) (x+3) 0 1)))))))

theorem sectionS (s : Nat → V) (w L P G T K B i X x U : Nat) :
    sat (sectionF w L P G T K B i X x U) s ↔
      Section (s w) (s L) (s P) (s G) (s T) (s K) (s B) (s i) (s X) (s x) (s U) := by
  simp only [sectionF,Section,iffS,exS,andS,rowS,sat,pairS,ruleS,push]

theorem section_exists (H : ZF V) (w L P G T K B i X x : V) :
    ∃ U : V, ∀ U', Section w L P G T K B i X x U' ↔ U' = U := by
  obtain ⟨W,hh⟩ := rangeSetExists H B
  have range : RangeSet B W := (hh W).mpr rfl
  obtain ⟨A,hA⟩ := H.2.2.2.2.1 W
  obtain ⟨C,hC⟩ := pairBound H A P
  obtain ⟨U,hU⟩ := sep H C (fun z => ∃ d p : V,
    row B i d ∧ p ∈ P ∧ pair z d p ∧ Rule w L P G T K i X x p d)
    (ex (ex (both (rowF 3 4 1) (both (.mem 0 5)
      (both (pairF 2 1 0) (ruleF 6 7 5 8 9 10 4 11 12 0 1))))))
    (push B (push i (push P (push w (push L (push G (push T (push K (push X fun _ => x)))))))))
    (by intros; simp only [exS,andS,rowS,sat,pairS,ruleS,push])
  have sec : Section w L P G T K B i X x U := by
    intro z
    refine (hU z).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨d,p,⟨D,id',dd⟩,hp,e,_⟩ := h
    exact hC d p z ((hA d).mpr ⟨D,(range D).mpr ⟨i,id'⟩,dd⟩) hp e
  exact ⟨U,fun U' => ⟨fun s => ext H (fun z => (s z).trans (sec z).symm),fun e => e.symm ▸ sec⟩⟩

def Table (w L P G T K A B i X Z : V) : Prop :=
  fam Z (el A) ∧ ∀ x U, val Z x U → Section w L P G T K B i X x U

def tableProgram : IU4102.F :=
  both (rankFamF 9 0) (.all (.all (.imp (valF 2 1 0) (sectionF 5 6 7 8 9 10 12 3 4 1 0))))

def tableArgs (w L P G T K A B : V) := push w (push L (push P (push G
  (push T (push K (push A fun _ => B))))))

theorem tableRead (w L P G T K A B i X Z : V) :
    FuncStep tableProgram (tableArgs w L P G T K A B) i X Z ↔ Table w L P G T K A B i X Z := by
  simp only [FuncStep,tableProgram,tableArgs,Table,rankFamS,andS,sat,valS,sectionS,push]

theorem table_exists (H : ZF V) (w L P G T K A B i X : V) :
    ∃ Z : V, ∀ Z', Table w L P G T K A B i X Z' ↔ Z' = Z := by
  obtain ⟨Z,gZ,read⟩ := makeGraph (A := el A) (B := fun _ => True) H
    ⟨A,fun _ => Iff.rfl⟩ (Section w L P G T K B i X)
    (ex (both (pairF 1 2 0) (sectionF 3 4 5 6 7 8 9 10 11 2 0)))
    (push w (push L (push P (push G (push T (push K (push B (push i fun _ => X))))))))
    (by intros; simp only [exS,andS,pairS,sectionS,push])
    (fun _ _ _ _ => trivial) (fun x _ => section_exists H w L P G T K B i X x)
  have tab : Table w L P G T K A B i X Z := ⟨gZ,fun x U v => ((read x U).mp v).2⟩
  refine ⟨Z,fun Z' => ⟨fun s => graphValUnique H s.1 gZ (fun x U => ?_),fun e => e.symm ▸ tab⟩⟩
  refine Iff.trans ?_ (read x U).symm
  refine ⟨fun v => ⟨(typed s.1 v).1,s.2 x U v⟩,?_⟩
  rintro ⟨xa,sec⟩
  obtain ⟨U',v⟩ := total s.1 xa
  have eq := ext H fun z => ((s.2 x U' v) z).trans (sec z).symm
  exact eq ▸ v


variable {w a L P G T K A B i X Z : V}

theorem rule_past {R x p d : V} (lad : ladder w a L) (pr : past X i R) :
    Rule w L P G T K i R x p d ↔ Rule w L P G T K i X x p d := by
  constructor
  · rintro (z|⟨j,Y,k,S,s,v,f,r,h⟩|⟨l,k,f,t⟩)
    · exact Or.inl z
    · exact Or.inr (Or.inl ⟨j,Y,k,S,s,((valPast pr).mp v).2,f,r,h⟩)
    · exact Or.inr (Or.inr ⟨l,k,f,t.1,fun n j u b Y nj ku nb y =>
        t.2 n j u b Y nj ku nb ((valPast pr).mpr ⟨ladderRankBelow lad nj,y⟩)⟩)
  · rintro (z|⟨j,Y,k,S,s,v,f,r,h⟩|⟨l,k,f,t⟩)
    · exact Or.inl z
    · exact Or.inr (Or.inl ⟨j,Y,k,S,s,(valPast pr).mpr ⟨succMem s,v⟩,f,r,h⟩)
    · exact Or.inr (Or.inr ⟨l,k,f,t.1,fun n j u b Y nj ku nb y =>
        t.2 n j u b Y nj ku nb ((valPast pr).mp y).2⟩)

def Names (w a L P G T K A B X : V) : Prop :=
  fam X (el a) ∧ ∀ i Z : V, val X i Z → ∀ x d p : V,
    rel Z x d p ↔ x ∈ A ∧ row B i d ∧ p ∈ P ∧ Rule w L P G T K i X x p d

/-- The same internal ordinal recursion computes the settled values of
all addresses at all ranks, even for nonstandard models. -/
theorem names_exist (H : ZF V) (oa : ord a) (lad : ladder w a L) (P G T K A B : V) :
    ∃ X : V, Names w a L P G T K A B X := by
  have build : RecTotal tableProgram (tableArgs w L P G T K A B) a := by
    intro i r _ _
    obtain ⟨Z,h⟩ := table_exists H w L P G T K A B i r
    exact ⟨Z,fun Y => (tableRead w L P G T K A B i r Y).trans (h Y)⟩
  obtain ⟨X,gg⟩ := internalFunctionalRecursion H oa build a (.inr rfl)
  refine ⟨X,gg.1,fun i Z iz x d p => ?_⟩
  obtain ⟨R,pr,s⟩ := gg.2 i Z (typed gg.1 iz).1 iz
  have tab := (tableRead w L P G T K A B i R Z).mp s
  constructor
  · rintro ⟨U,xu,z,zu,zp⟩
    obtain ⟨d',p',bd,hp,zp',h⟩ := (tab.2 x U xu z).mp zu
    obtain ⟨rfl,rfl⟩ := pairInj zp zp'
    exact ⟨(typed tab.1 xu).1,bd,hp,(rule_past lad pr).mp h⟩
  · rintro ⟨xa,bd,hp,h⟩
    obtain ⟨U,xu⟩ := total tab.1 xa
    obtain ⟨z,zp⟩ := pairExists H d p
    exact ⟨U,xu,z,(tab.2 x U xu z).mpr ⟨d,p,bd,hp,zp,(rule_past lad pr).mpr h⟩,zp⟩

end IU4101CodedForce.Ground

