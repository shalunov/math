import L821Second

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

def pad (w : Word) : Tape := fun i => w[i]?.getD false

theorem pad_ofFn {n} (t : Fin n → Bool) : pad (List.ofFn t) = padWord t := by
  funext i
  unfold pad padWord
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

theorem pad_mem (w : Word) : pad w ∈ rawCylinder w := by
  change tapePrefix (pad w) _ = w
  apply List.ext_getElem
  · simp
  intro i _ l
  simp [tapePrefix,pad]

theorem IFun.padding (z : ZFModel M) :
    ∃ f : Word → IC M, IFun z f ∧ ∀ w, (f w).val = pad w := by
  apply IPred.stream
  let i := IFun.snd z Word ℕ
  let w := IFun.fst z Word ℕ
  refine ((i.zip (IFun.const z _ (1:ℕ))).memOf w).congr ?_
  rintro ⟨w,j⟩
  change pair (nat j) (nat 1) ∈ listCode (w.map Bool.toNat) ↔ pad w j = true
  rw [digit_mem]
  by_cases l : j < w.length
  · simp [pad,l]
  · simp [pad,l]

def descend (x : Tape) (k : ℕ) : ℕ → ℕ
  | 0 => k
  | n+1 => if x n then (descend x k n).unpair.2 else (descend x k n).unpair.1

theorem descend_tail (x : Tape) (k n : ℕ) :
    descend x k (n+1) = descend (fun i => x (i+1)) (if x 0 then k.unpair.2 else k.unpair.1) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [descend,ih]; rfl

theorem descend_node (x : Tape) (k n : ℕ) :
    descend x k n = loadNode n k (fun i => x i) := by
  induction n generalizing k x with
  | zero => rfl
  | succ n ih => rw [descend_tail,ih,loadNode]; rfl

theorem IFun.lookup {f : X → ℕ} {g : X → IC M} (a : IFun z f) (b : IFun z g) :
    IFun z (fun t => Lookup.read (getTable (f t)) (g t).val) := by
  let i := (IFun.snd z X (ℕ × ℕ)).app1
  let k := (IFun.snd z X (ℕ × ℕ)).app2
  have st := (i.add (IFun.const z _ (1:ℕ))).zip
    (IFun.cond ((b.up (ℕ × ℕ)).atReal i) k.split.app2 k.split.app1)
  have r := IFun.iter (p:=fun t n => (n,descend (g t).val (f t).unpair.2 n))
    ((IFun.const z X (0:ℕ)).zip a.split.app2) st (fun _ => rfl) (fun _ _ => rfl)
  exact (r.app2.comp ((IFun.id z X).zip a.split.app1)).congr fun _ => descend_node _ _ _

theorem IFun.answer {p : X → IP M} {x : X → IC M} {n : X → ℕ}
    (a : IFun z p) (b : IFun z x) (c : IFun z n) :
    IFun z (fun u => response (p u).val (x u).val (n u)) := (a.atPlay c).lookup b

theorem IFun.opponent {p : X → IP M} {x : X → IC M} (a : IFun z p) (b : IFun z x) :
    ∃ q : X → IP M, IFun z q ∧
      ∀ u, (q u).val = fun i => banName (decodedBans (p u).val (x u).val i) := by
  apply IFun.stream
  exact ((a.up ℕ).answer (b.up ℕ) (IFun.snd z X ℕ)).canonical

theorem IFun.plotMove {p : X → IP M} {x : X → IC M} {n : X → ℕ} {s : List ℕ → ℕ}
    (h : IFun z s) (a : IFun z p) (b : IFun z x) (c : IFun z n) :
    IFun z (fun t => withBans s (decodedBans (p t).val (x t).val) (2*n t)) := by
  obtain ⟨q,hq,eq⟩ := a.opponent b
  have m := (h.runDigit false).comp (hq.zip ((IFun.const z X (2:ℕ)).mul c))
  exact m.congr fun t => congrArg (fun v => run s v false (2*n t)) (eq t)

theorem IFun.plotX {p : X → IP M} {x : X → IC M} {n : X → ℕ} {s : List ℕ → ℕ}
    (h : IFun z s) (a : IFun z p) (b : IFun z x) (c : IFun z n) :
    IPred z (fun t => firstTape (firstGame s) (decodedBans (p t).val (x t).val) (n t) = true) := by
  refine ((h.plotMove a b c).split.app1.equal (IFun.const z X (1:ℕ))).congr fun t => ?_
  rw [← first_x]
  exact beq_iff_eq.symm

theorem IFun.plotY {p : X → IP M} {x : X → IC M} {n : X → ℕ} {s : List ℕ → ℕ}
    (h : IFun z s) (a : IFun z p) (b : IFun z x) (c : IFun z n) :
    IPred z (fun t => secondTape (firstGame s) (decodedBans (p t).val (x t).val) (n t) = true) := by
  refine ((h.plotMove a b c).split.app2.equal (IFun.const z X (1:ℕ))).congr fun t => ?_
  rw [← first_y]
  exact beq_iff_eq.symm

theorem IFun.verifies {p : X → IP M} {x : X → IC M} {n : X → ℕ} {s : List ℕ → ℕ}
    {b : ℕ → ℕ} (h : IFun z s) (hb : playIn M b)
    (a : IFun z p) (r : IFun z x) (c : IFun z n) :
    IPred z (fun t => testPrefix (firstGame s) b (p t).val (n t) (x t).val) := by
  let j := IFun.snd z X ℕ
  have l := ((a.up ℕ).answer (r.up ℕ) j).banOK
    ((IFun.const z _ (⟨b,hb⟩ : IP M)).atPlay j)
  have d := ((r.up ℕ).atReal j).iff (h.plotX (a.up ℕ) (r.up ℕ) j)
  have e := d.congr (Q:=fun u : X × ℕ => (x u.1).val u.2 =
      firstTape (firstGame s) (decodedBans (p u.1).val (x u.1).val) u.2)
    fun _ => Bool.eq_iff_iff.symm
  exact ((j.lt (c.up ℕ)).imp (l.and e)).all

theorem IFun.widthOf {p : X → IP M} {n : X → ℕ} (a : IFun z p) (c : IFun z n) :
    IFun z (fun t => width (p t).val (n t)) := by
  let k := IFun.snd z X ℕ
  let i := IFun.snd z (X × ℕ) ℕ
  have h := (i.lt ((c.up ℕ).up ℕ)).and
    ((((a.up ℕ).up ℕ).atPlay i).split.app1.equal (k.up ℕ))
  apply IFun.maxOf ((c.up ℕ |>.equal k).or h.ex)
  intro x j
  change width (p x).val (n x) ≤ j ↔ ∀ k,
    n x = k ∨ (∃ i, i < n x ∧ ((p x).val i).unpair.1 = k) → k ≤ j
  rw [width,max_le_iff,Finset.sup_le_iff]
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨l,r⟩ _ (rfl|⟨i,h,rfl⟩)
    · exact l
    · exact r i h
  · exact fun r => ⟨r _ (Or.inl rfl),fun i h => r _ (Or.inr ⟨i,h,rfl⟩)⟩

end IU821Internal

