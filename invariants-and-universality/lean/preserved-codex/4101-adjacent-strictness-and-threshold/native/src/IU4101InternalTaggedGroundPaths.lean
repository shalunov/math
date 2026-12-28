import IU4101InternalGroundHierarchy
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form IU4102.Native
universe u
variable {V : Type u} [Membership V V]

def TaggedParentStep (w f root i R y : V) : Prop :=
  (i ∉ w ∧ y = root) ∨ (i ∈ w ∧ ∃ x : V, val f i x ∧
    ((void i ∧ pair y x root) ∨
      (∃ j t : V, succ j i ∧ val R j t ∧ pair y x t)))

def taggedParentCode : IU4102.F :=
  alt (both (.imp (.mem 1 3) .bot) (.eq 0 5))
    (both (.mem 1 3) (ex (both (valF 5 2 0)
      (alt (both (voidF 2) (pairF 1 0 6))
        (ex (ex (both (succF 1 4) (both (valF 5 1 0) (pairF 3 2 0)))))))))

theorem taggedParentRead (w f root i R y : V) :
    FuncStep taggedParentCode (push w (push f fun _ => root)) i R y ↔
      TaggedParentStep w f root i R y := by
  simp only [FuncStep,taggedParentCode,TaggedParentStep,orS,andS,exS,sat,valS,pairS,
    voidS,succS,push]

theorem taggedCarry_total (H : ZF V) {w f root : V} (hw : omega w) (fm : fam f (el w)) :
    RecTotal taggedParentCode (push w (push f fun _ => root)) w := by
  classical
  let args := push w (push f fun _ => root)
  change RecTotal taggedParentCode args w
  intro i R _ rg
  by_cases iw : i ∈ w
  · obtain ⟨x,ix⟩ := total fm iw
    rcases natCases H hw i iw with iz|⟨j,_,sj⟩
    · obtain ⟨z,pz⟩ := pairExists H x root
      refine ⟨z,fun t => (taggedParentRead w f root i R t).trans ⟨?_,?_⟩⟩
      · rintro (⟨n,_⟩|⟨_,x',xv,⟨_,pp⟩|⟨k,_,sk,_,_⟩⟩)
        · exact (n iw).elim
        · exact pairEq H ((unique fm xv ix) ▸ pp) pz
        · exact (iz k (succMem sk)).elim
      · intro e
        exact .inr ⟨iw,x,ix,.inl ⟨iz,e.symm ▸ pz⟩⟩
    · obtain ⟨y,jy⟩ := total rg.1 (succMem sj)
      obtain ⟨z,pz⟩ := pairExists H x y
      refine ⟨z,fun t => (taggedParentRead w f root i R t).trans ⟨?_,?_⟩⟩
      · rintro (⟨n,_⟩|⟨_,x',xv,⟨iz,_⟩|⟨k,u,sk,ku,pp⟩⟩)
        · exact (n iw).elim
        · exact (iz j (succMem sj)).elim
        · have eq := predEq H sk sj
          subst k
          have e := unique fm xv ix
          have e' := unique rg.1 ku jy
          subst x'
          subst u
          exact pairEq H pp pz
      · intro e
        exact .inr ⟨iw,x,ix,.inr ⟨j,y,sj,jy,e.symm ▸ pz⟩⟩
  · exact ⟨root,fun z => (taggedParentRead w f root i R z).trans
      ⟨fun h => h.elim And.right (fun t => (iw t.1).elim),fun e => .inl ⟨iw,e⟩⟩⟩

theorem taggedCarry (H : ZF V) {w f root : V} (hw : omega w) (fm : fam f (el w)) :
    ∃ G : V, RecGraph taggedParentCode (push w (push f fun _ => root)) w G ∧
      (∀ n z x : V, val G n z → val f n x → ∃ y : V, pair z x y) ∧
      ∀ n z x : V, val G n z → val f n x →
        (void n → pair z x root) ∧
        ∀ j y : V, succ j n → val G j y → pair z x y := by
  classical
  obtain ⟨G,gg⟩ := internalFunctionalRecursion H (omegaOrd H hw) (taggedCarry_total (root := root) H hw fm) w (.inr rfl)
  have actual (n z : V) (v : val G n z) : ∃ R, past G n R ∧ TaggedParentStep w f root n R z := by
    obtain ⟨R,pr,step⟩ := gg.2 n z (typed gg.1 v).1 v
    exact ⟨R,pr,(taggedParentRead w f root n R z).mp step⟩
  refine ⟨G,gg,?_,?_⟩
  · intro n z x gz nx
    obtain ⟨_,_,step⟩ := actual n z gz
    rcases step with ⟨nW,_⟩|⟨_,x',vx,h⟩
    · exact (nW (typed gg.1 gz).1).elim
    have e := unique fm vx nx
    subst x'
    exact h.elim (fun q => ⟨root,q.2⟩) (fun ⟨_,y,_,_,p⟩ => ⟨y,p⟩)
  · intro n z x gz nx
    obtain ⟨R,pR,step⟩ := actual n z gz
    rcases step with ⟨nW,_⟩|⟨_,x',vx,h⟩
    · exact (nW (typed gg.1 gz).1).elim
    have e := unique fm vx nx
    subst x'
    rcases h with ⟨iz,p⟩|⟨j,z',sj,jz,pp⟩
    · exact ⟨fun _ => p,fun k _ sk => (iz k (succMem sk)).elim⟩
    · refine ⟨fun iz => (iz j (succMem sj)).elim,fun k y sk ky => ?_⟩
      have e := predEq H sk sj
      subst k
      exact unique gg.1 ((valPast pR).mp jz).2 ky ▸ pp

theorem taggedCarry_injective (H : ZF V) {w f f' G : V}
    (fm : fam f (el w)) (fm' : fam f' (el w)) (gm : fam G (el w))
    (read : ∀ n z x : V, val G n z → val f n x → ∃ y : V, pair z x y)
    (read' : ∀ n z x : V, val G n z → val f' n x → ∃ y : V, pair z x y) :
    f = f' := by
  have compare (n x x' : V) (fx : val f n x) (fx' : val f' n x') : x = x' := by
    obtain ⟨z,nz⟩ := total gm (typed fm fx).1
    obtain ⟨_,p⟩ := read n z x nz fx
    obtain ⟨_,p'⟩ := read' n z x' nz fx'
    exact (pairInj p p').1
  refine graphValUnique H fm fm' (fun n x => ⟨?_,?_⟩)
  · intro fx
    obtain ⟨x',fx'⟩ := total fm' (typed fm fx).1
    exact (compare n x x' fx fx').symm ▸ fx'
  · intro fx'
    obtain ⟨x',fx⟩ := total fm (typed fm' fx').1
    exact compare n x' x fx fx' ▸ fx


def renameTagged (n : Nat) : Nat := match n with
  | 0 => 0 | 1 => 3 | 2 => 2 | _+3 => 4

theorem tagged_family_code (w root f z : V) :
    sat (ex (both (pairF 1 2 0)
      (reindex renameTagged (recGraphF taggedParentCode 1 0 1))))
      (push z (push f (push w fun _ => root))) ↔
    ∃ y : V, pair z f y ∧ RecGraph taggedParentCode (push w (push f fun _ => root)) w y := by
  simp only [exS,andS,pairS,push]
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  let env : Nat → V := push y (push w (push f fun _ => root))
  have h (n : Nat) : env n =
      (push y (push z (push f (push w fun _ => root)))) (renameTagged n) := by
    rcases n with _|_|_|n <;> simp only [env,renameTagged,push]
  rw [reindexSat (recGraphF taggedParentCode 1 0 1) renameTagged _ env (fun n => (h n).symm)]
  rw [recGraphS]
  have ee : (fun n => env (1+n)) = (push w (push f fun _ => root)) := by
    funext n
    rcases n with _|_|n <;> simp only [env,push,Nat.add_zero,Nat.add_succ,Nat.one_add]
  rw [ee]
  rfl

theorem tagged_family_embedding (H : ZF V) {w root A : V} (hw : omega w)
    (legal : ∀ f : V, f ∈ A → fam f (el w)) :
    ∃ B : V, emb (el A) (el B) ∧ ∀ G : V, G ∈ B ↔
      ∃ f : V, f ∈ A ∧ RecGraph taggedParentCode (push w (push f fun _ => root)) w G := by
  obtain ⟨F,ff,rd⟩ := makeGraph (A := el A) (B := fun _ => True)
    H ⟨A,fun _ => Iff.rfl⟩
    (fun f G => RecGraph taggedParentCode (push w (push f fun _ => root)) w G)
    (ex (both (pairF 1 2 0) (reindex renameTagged (recGraphF taggedParentCode 1 0 1))))
    (push w fun _ => root) (fun f z => tagged_family_code w root f z)
    (fun _ _ _ _ => trivial) (by
      intro f fa
      have tot := taggedCarry_total (root := root) H hw (legal f fa)
      obtain ⟨G,gg⟩ := internalFunctionalRecursion H (omegaOrd H hw) tot w (.inr rfl)
      exact ⟨G,fun G' => ⟨fun s => recUnique H (omegaOrd H hw) (.inr rfl) tot s gg,
        fun e => e.symm ▸ gg⟩⟩)
  obtain ⟨B,hB⟩ := rangeSetExists H F
  have actual := (hB B).mpr rfl
  have lift (f G : V) (fa : f ∈ A)
      (gg : RecGraph taggedParentCode (push w (push f fun _ => root)) w G) :
      ∀ n z x : V, val G n z → val f n x → ∃ y : V, pair z x y := by
    obtain ⟨J,jg,out,_⟩ := taggedCarry (root := root) H hw (legal f fa)
    have eq := recUnique H (omegaOrd H hw) (.inr rfl)
      (taggedCarry_total (root := root) H hw (legal f fa)) jg gg
    exact eq ▸ out
  refine ⟨B,⟨F,⟨?_,ff.2⟩,?_⟩,?_⟩
  · intro p h
    obtain ⟨f,G,fa,_,pr⟩ := ff.1 p h
    exact ⟨f,G,fa,(actual G).mpr ⟨f,p,h,pr⟩,pr⟩
  · intro f f' G g g'
    obtain ⟨fa,gf⟩ := (rd f G).mp g
    obtain ⟨fa',gf'⟩ := (rd f' G).mp g'
    exact taggedCarry_injective H (legal f fa) (legal f' fa') gf.1
      (lift f G fa gf) (lift f' G fa' gf')
  · intro G
    exact (actual G).trans (exists_congr fun f => rd f G)

end IU4101InternalCollapse
