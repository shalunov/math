import IU611RankReflection

/-! Realizing the pure language with only the listed ordinal parameters. No arbitrary element of the ambient model is made a constant. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable [z : ZF M] {a b c d e f g h i j k l m n p q r s t v w x y : M.obj}

variable {u : M.obj} {ρ : Nat → M.obj}

def Prepared (M : Sets.{u}) (a u : M.obj) (ρ : Nat → M.obj) :=
  ∃ n f s, M.mem n M.omega ∧ OrdList M n f ∧ M.Map s M.omega a ∧
    Tail M u n f s ∧ stackView M s = ρ

theorem preparedBase (hu : M.mem u a) : Prepared M a u (env u) := by
  obtain ⟨s,m,l⟩ := makeGraph (P:=fun _ y => y = u) (a:=M.omega) (b:=a)
    (by apply D.binary;fo) (fun _ _ => ⟨_,hu,rfl⟩)
    (fun _ _ _ _ _ _ h e => h.trans e.symm)
  refine ⟨_,M.empty,s,z.infinity.1.1,⟨graph (mapEmpty M M.empty),fun _ _ e =>
    (z.empty_spec _ e).elim⟩,m,fun i hi => ⟨fun e => (z.empty_spec _ e).elim,fun _ => ?_⟩,
    funext fun n => l _ (numMem M n)⟩
  rw [←l _ hi]
  exact (m.2 _ hi).2

theorem Prepared.cons (h : Prepared M a u ρ) (hx : M.mem x a) (o : M.Ordinal x) :
    Prepared M a u (push x ρ) := by
  obtain ⟨n,f,s,hn,hf,m,tail,rfl⟩ := h
  obtain ⟨t,mt,p⟩ := prepend m hx
  have hs := z.infinity.1.2 _ hn
  obtain ⟨g,mg,sub⟩ := restrictMap mt (omegaTrans M _ hs)
  refine ⟨_,_,_,hs,⟨graph mg,?_⟩,mt,?_,pushView mt p m⟩
  · intro i y hy
    obtain ⟨hi,rfl⟩ := val (graph mg) hy
    rw [restricted (graph mt) (graph mg) sub hi]
    rcases pred (omegaTrans M _ hs _ hi) with rfl|⟨k,hk,rfl⟩
    · rw [p.zero mt];exact o
    have l := (natOrdinal hs).1 _ hi _ (succMem.mpr (.inr rfl))
    have km : M.mem k n := (succMem.mp l).resolve_right
      (fun e => irreflexive _ (show M.mem (M.succ n) (M.succ n) from e ▸ hi))
    rw [p.next m mt hk]
    have w := (tail _ hk).1 km _ (hf.1.2 _ km)
    rw [←(val (graph m) w).2]
    exact hf.2 _ _ (hf.1.2 _ km)
  intro i hi
  refine ⟨fun _ _ q => sub _ q,fun no => ?_⟩
  rcases pred hi with rfl|⟨k,hk,rfl⟩
  · exact (no (succMem.mpr (zeroSmall hn).symm)).elim
  exact p.2 _ hk _ rfl _ ((tail _ hk).2 (fun l => no (succMem.mpr (leSucc l hn))))

theorem Tail.unique (h : Tail M u n f s) (k : Tail M u n f t)
    (hf : OrdList M n f) (ms : M.Map s M.omega a) (mt : M.Map t M.omega a) : s = t := by
  apply graphExt (graph ms) (graph mt)
  intro i hi
  have eq {x} (p : M.atPair s i x) (q : M.atPair t i x) :=
    (val (graph ms) p).2.symm.trans (val (graph mt) q).2
  by_cases l : M.mem i n
  · exact eq ((h _ hi).1 l _ (hf.1.2 _ l)) ((k _ hi).1 l _ (hf.1.2 _ l))
  exact eq ((h _ hi).2 l) ((k _ hi).2 l)

def coreEnv (M : Sets.{u}) (u : M.obj) :=
  push M.omega (push M.empty (push M.one (push M.two (env u))))

theorem corePrepared (hu : M.mem u a) (hw : M.mem M.omega a) (tr : M.isTrans a) :
    Prepared M a u (coreEnv M u) := by
  have o := z.infinity.1.1
  have p := z.infinity.1.2 _ o
  have q := z.infinity.1.2 _ p
  exact ((((preparedBase hu).cons (tr _ hw _ q) (natOrdinal q)).cons
    (tr _ hw _ p) (natOrdinal p)).cons (tr _ hw _ o) (natOrdinal o)).cons hw (omegaOrdinal M)

end IU611.L
