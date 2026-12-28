/-
Adequacy for the standard Turing reducibility in Mathlib. In particular an
index is available separately for each finite-jump comparison. This theorem
does not introduce an oracle-computable infinitely long index sequence.
-/
import IU42Finite

set_option autoImplicit false
namespace IUA42

theorem track_get (y : Tape) (i : ℕ) :
    Tracks (oracle y i) fun k => (pref y k)[i]? := by
  apply Tracks.total
  · intro k w hw
    by_cases h : i < k
    · rw [pref_get _ h] at hw
      exact (Option.some.inj hw).symm
    · rw [List.getElem?_eq_none (by simp; omega)] at hw
      contradiction
  · exact ⟨i+1,fun _ hk => pref_get _ hk⟩

abbrev ApproxFn := ℕ × List ℕ → Option ℕ
def Approx (y : Tape) (f : ℕ →. ℕ) : Prop :=
  ∃ a : ApproxFn, Primrec a ∧ ∀ i, Tracks (f i) fun k => a (i,pref y k)

namespace Approx
variable {y : Tape} {f g : ℕ →. ℕ}

theorem ofPrim {f : ℕ → ℕ} (h : Primrec f) : Approx y fun i => Part.some (f i) :=
  ⟨_, Primrec.option_some.comp (h.comp .fst), fun i => Tracks.pure (f i)⟩

theorem pair (hf : Approx y f) (hg : Approx y g) :
    Approx y fun n => Nat.pair <$> f n <*> g n := by
  obtain ⟨a,ha,hta⟩ := hf
  obtain ⟨b,hb,htb⟩ := hg
  let p : ApproxFn := fun z => (a z).bind fun i => (b z).bind fun j => some (Nat.pair i j)
  have hp : Primrec p :=
    ha.option_bind ((hb.comp .fst).option_bind
      (Primrec.option_some.comp (Primrec₂.natPair.comp (Primrec.snd.comp .fst) .snd)).to₂).to₂
  refine ⟨p,hp,fun n => ?_⟩
  have h : Nat.pair <$> f n <*> g n =
      (f n).bind fun i => (g n).bind fun j => Part.some (Nat.pair i j) := by
    ext v
    simp [Seq.seq, Part.mem_bind_iff, Part.mem_map_iff,eq_comm]
  dsimp only
  rw [h]
  exact (hta n).bind (q := fun i => (g n).bind fun j => Part.some (Nat.pair i j))
    (b := fun i k => (b (n,pref y k)).bind fun j => some (Nat.pair i j))
    (fun i => (htb n).bind (q := fun j => Part.some (Nat.pair i j))
      (b := fun j _ => some (Nat.pair i j)) (fun j => Tracks.pure _))

theorem comp (hf : Approx y f) (hg : Approx y g) : Approx y fun n => (g n).bind f := by
  obtain ⟨a,ha,hta⟩ := hf
  obtain ⟨b,hb,htb⟩ := hg
  exact ⟨_,hb.option_bind (ha.comp (Primrec.snd.pair (Primrec.snd.comp .fst))).to₂,
    fun i => (htb i).bind (q := f) (b := fun j k => a (j,pref y k)) hta⟩

def loop (a b : ApproxFn) (z : ℕ × List ℕ) : Option ℕ :=
  Nat.rec (motive := fun _ => Option ℕ) (a (z.1.unpair.1,z.2))
    (fun j ih => ih.bind fun v => b (Nat.pair z.1.unpair.1 (Nat.pair j v),z.2)) z.1.unpair.2

theorem loop_pr {a b : ApproxFn} (ha : Primrec a) (hb : Primrec b) : Primrec (loop a b) := by
  let step := fun (z : ℕ × List ℕ) (q : ℕ × Option ℕ) => q.2.bind fun v =>
    b (Nat.pair z.1.unpair.1 (Nat.pair q.1 v),z.2)
  have hs : Primrec₂ step :=
    ((Primrec.snd.comp .snd).option_bind
      (hb.comp ((Primrec₂.natPair.comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.fst.comp .fst))))
        (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp .fst)) .snd)).pair
          (Primrec.snd.comp (Primrec.fst.comp .fst)))).to₂).to₂
  exact Primrec.nat_rec' (Primrec.snd.comp (Primrec.unpair.comp .fst))
    (ha.comp ((Primrec.fst.comp (Primrec.unpair.comp .fst)).pair .snd)) hs

theorem prec (hf : Approx y f) (hg : Approx y g) :
    Approx y fun p => match p.unpair with
      | (a,n) => Nat.rec (motive := fun _ => Part ℕ) (f a)
          (fun j ih => ih.bind fun v => g (Nat.pair a (Nat.pair j v))) n := by
  obtain ⟨a,ha,hta⟩ := hf
  obtain ⟨b,hb,htb⟩ := hg
  refine ⟨loop a b,loop_pr ha hb,fun p => ?_⟩
  dsimp only [loop]
  cases p.unpair with
  | mk i n =>
    induction n with
    | zero => exact hta i
    | succ n ih =>
      exact ih.bind (q := fun v => g (Nat.pair i (Nat.pair n v)))
        (b := fun v k => b (Nat.pair i (Nat.pair n v),pref y k))
        (fun v => htb _)

theorem rfind (hf : Approx y f) :
    Approx y fun i => Nat.rfind (fun n => (fun m => decide (m = 0)) <$> f (Nat.pair i n)) := by
  obtain ⟨a,ha,hta⟩ := hf
  let app := fun (z : ℕ × List ℕ) i => a (Nat.pair z.1 i,z.2)
  have happ : Primrec₂ app :=
    (ha.comp ((Primrec₂.natPair.comp (Primrec.fst.comp .fst) .snd).pair
      (Primrec.snd.comp .fst))).to₂
  refine ⟨_,seek_pr happ (Primrec.list_length.comp .snd),fun i => ?_⟩
  simp only [app,pref_len]
  exact Tracks.search (a := fun j k => a (Nat.pair i j,pref y k))
    (p := fun j => f (Nat.pair i j)) fun j => hta _

theorem ofNat (h : Nat.RecursiveIn (bits y) f) : Approx y f := by
  induction h with
  | zero => exact ofPrim (.const 0)
  | succ => exact ofPrim .succ
  | left => exact ofPrim (Primrec.fst.comp .unpair)
  | right => exact ofPrim (Primrec.snd.comp .unpair)
  | oracle g hg =>
    rw [Set.mem_singleton_iff.mp hg]
    exact ⟨_,Primrec.list_getElem?.comp .snd .fst,track_get y⟩
  | pair _ _ ih ih' => exact ih.pair ih'
  | comp _ _ ih ih' => exact ih.comp ih'
  | prec _ _ ih ih' => exact ih.prec ih'
  | rfind _ ih => exact ih.rfind

theorem code (h : Approx y f) : ∃ e, phi y e = f := by
  obtain ⟨a,ha,ht⟩ := h
  obtain ⟨c,hc⟩ := compiler (a := fun z => a z.2) (ha.comp .snd)
  refine ⟨Nat.pair c 0,funext fun i => Part.ext fun v => ⟨?_,?_⟩⟩
  · intro hv
    obtain ⟨k,hk⟩ := hc.sound hv
    exact (ht i).sound hk
  · intro hv
    exact hc.answer (fun k u hu => Part.mem_unique ((ht i).sound hu) hv) ((ht i).full hv).get

end Approx

theorem recursive_iff_code (y : Tape) (f : ℕ →. ℕ) :
    Nat.RecursiveIn (bits y) f ↔ ∃ e, phi y e = f := by
  refine ⟨fun h => (Approx.ofNat h).code, ?_⟩
  rintro ⟨e,rfl⟩
  have h := (phi_rec y).comp ((Primrec.const e).pair (Primrec.id (α := ℕ))).computableIn
  have h' := RecursiveIn.iff_nat.mp h
  exact h'

def Reads (y : Tape) (e : ℕ) (x : Tape) : Prop :=
  ∀ i, (x i).toNat ∈ phi y e i

theorem red_iff (x y : Tape) : Red x y ↔ ∃ e, Reads y e x := by
  rw [show Red x y ↔ Nat.RecursiveIn (bits y) (oracle x) from RecursiveIn.iff_nat,
    recursive_iff_code]
  exact ⟨fun ⟨e,h⟩ => ⟨e,fun i => Part.eq_some_iff.mp (congrFun h i)⟩,
    fun ⟨e,h⟩ => ⟨e,funext fun i => Part.eq_some_iff.mpr (h i)⟩⟩

end IUA42
