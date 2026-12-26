import L821Blocks

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z} {z : ZFModel M}

variable {X Y W : Type} [GameData M X] [GameData M Y] [GameData M W]
open InvariantsUniversality.Chapter8.ClassHitTests
open scoped ENNReal

def catX (p : ℕ → ℕ) : Tape := fun i => pad (track (before p (i+1))) i

def catY (p : ℕ → ℕ) : Tape := fun i => decide ((p (2*i+1)).unpair.2 = 1)

def catPay (R : Z) (p : ℕ → ℕ) : Prop := ¬ holds R (catX p) (catY p)

theorem IFun.witnessBit {p : X → ℕ → ℕ} {n : X → ℕ}
    (a : IFun z (fun t : X × ℕ => p t.1 t.2)) (b : IFun z n) :
    IPred z (fun x => catY (p x) (n x) = true) := by
  let i := ((IFun.const z X (2:ℕ)).mul b).add (IFun.const z X (1:ℕ))
  exact ((a.comp ((IFun.id z X).zip i)).split.app2.equal
    (IFun.const z X (1:ℕ))).congr fun _ => (decide_eq_true_iff).symm

theorem category_formula (z : ZFModel M) {R : Z} (hR : R ∈ M) :
    IPred z (fun p : IP M => catPay R p.val) := by
  let p := IFun.fst z (IP M) ℕ
  let i := IFun.snd z (IP M) ℕ
  let k := i.add (IFun.const z _ (1:ℕ))
  have h := IFun.beforeOf (f:=fun u : IP M × ℕ => u.1.val)
    ((p.up ℕ).atPlay (IFun.snd z _ ℕ)) k
  obtain ⟨f,hf,eq⟩ := IFun.padding z
  have dx : IPred z (fun u : IP M × ℕ => catX u.1.val u.2 = true) :=
    ((hf.comp h.tracked).atReal i).congr fun _ => by rw [eq]; exact Iff.rfl
  have dy : IPred z (fun u : IP M × ℕ => catY u.1.val u.2 = true) :=
    IFun.witnessBit (p:=fun u : IP M × ℕ => u.1.val)
      ((p.up ℕ).atPlay (IFun.snd z _ ℕ)) i
  obtain ⟨x,a,r⟩ := IPred.stream (f:=fun u : IP M => catX u.val) dx
  obtain ⟨y,b,t⟩ := IPred.stream (f:=fun u : IP M => catY u.val) dy
  exact (a.relates b hR).not.congr fun u => by rw [r,t]; exact Iff.rfl

theorem category_determined (z : ZFModel M) (ad : AD M) {R : Z} (hR : R ∈ M) :
    Determined M (catPay R) := IPred.det (P:=catPay R) (category_formula z hR) ad

def turnPair (s : List ℕ → ℕ) (h : List ℕ) (j i : ℕ) :=
  h ++ [Nat.pair i j] ++ [s (h ++ [Nat.pair i j])]

theorem IFun.turn {s : List ℕ → ℕ} {h : X → List ℕ} {j i : X → ℕ}
    (a : IFun z s) (b : IFun z h) (c : IFun z j) (d : IFun z i) :
    IFun z (fun u => turnPair s (h u) (j u) (i u)) :=
  let k := b.snoc (d.npair c)
  k.snoc (a.comp k)

def requirements (s : List ℕ → ℕ) : CategoryPrefixSystem (List ℕ) ℕ where
  word := track
  next := turnPair s
  grows := by
    intro h j i
    unfold turnPair
    rw [track_append,track_append,List.length_append,List.length_append,track_singleton]
    have := block_pos (Nat.pair i j)
    omega
  opens := by
    rintro h j O ho ⟨x,hx⟩
    obtain ⟨w,hw⟩ := rawExtension_covers_open (track h) O ho x hx
    refine ⟨storeWord w.val,Set.Subset.trans (tail_prefix_forces_cylinder ?_) hw⟩
    unfold turnPair
    rw [track_append,track_append,track_singleton,block_enc]
    exact ⟨_,rfl⟩

def bank (s : List ℕ → ℕ) (n : ℕ) :=
  (requirements s).guard (readList n.unpair.1) n.unpair.2

theorem bank_dense (s : List ℕ → ℕ) (n : ℕ) : Dense (bank s n) :=
  (requirements s).guard_dense _ _

theorem bank_generic {s : List ℕ → ℕ} {x : Tape} (h : x ∈ ⋂ n, bank s n) :
    x ∈ (requirements s).generic := by
  refine Set.mem_iInter.mpr fun u => Set.mem_iInter.mpr fun j => ?_
  simpa only [bank,Nat.unpair_pair,read_store] using
    Set.mem_iInter.mp h (Nat.pair (storeList u) j)

end IU821Internal

