import RR.ModelChartReader
/-! Internal fair counting on the interleaving of the pair tape and the seed. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {X Y : Γ → Real M}
variable {m n x y z w a c h d l r s t p q : N M} {E b U Z α β : Real M} {f g : Fn M}


def pairPart (a : Real M) := tape (fun i => bit a (ev i))
def seedPart (a : Real M) := tape (fun i => bit a (S (ev i)))

theorem pairD (v : RV A X) : RV A (fun z => pairPart (X z)) :=
  let t := Num.norm (V.last A)
  FnV.tape (bitD v.up (t.add t))

theorem seedD (v : RV A X) : RV A (fun z => seedPart (X z)) :=
  let t := Num.norm (V.last A)
  FnV.tape (bitD v.up (t.add t).s)

theorem pair_bit (a : Real M) (i : N M) : bit (pairPart a) i = bit a (ev i) :=
  let t := Num.norm (V.root M)
  have v : Inside (fun j => bit a (ev j)) := graph_exists (bitD (RV.const _) (t.add t))
  (v.bit_tape _).trans (bit_bool _ _)

theorem seed_bit (a : Real M) (i : N M) : bit (seedPart a) i = bit a (S (ev i)) :=
  let t := Num.norm (V.root M)
  have v : Inside (fun j => bit a (S (ev j))) := graph_exists (bitD (RV.const _) (t.add t).s)
  (v.bit_tape _).trans (bit_bool _ _)

theorem pair_join (a b : Real M) : pairPart (join a b) = a :=
  Real.by_bit fun i => (pair_bit _ _).trans (join_spec a b i).1

theorem seed_join (a b : Real M) : seedPart (join a b) = b :=
  Real.by_bit fun i => (seed_bit _ _).trans (join_spec a b i).2

theorem pair_agree (u : Agree α β n) (v : ev m ≤ n) : Agree (pairPart α) (pairPart β) m := by
  intro i h
  rw [pair_bit,pair_bit,u _ (tll (trans (next _) (evlt h)) v)]

theorem seed_agree (u : Agree α β n) (v : ev m ≤ n) : Agree (seedPart α) (seedPart β) m := by
  intro i h
  rw [seed_bit,seed_bit,u _ (tll (evlt h) v)]

theorem combine_agree (u : Agree (pairPart α) (pairPart β) m)
    (v : Agree (seedPart α) (seedPart β) m) : Agree α β (ev m) := by
  have r {i : N M} (h : ev i < ev m) : i < m :=
    (total _ _).resolve_left (fun t => ne_of_lt (llt (sum_mono t t) h) rfl)
  intro j h
  rcases parity j with ⟨i,rfl|rfl⟩
  · simpa only [pair_bit] using u i (r h)
  simpa only [seed_bit] using v i (r (trans (next _) h))

theorem from_word {a b : Real M} (e : Cyl a m = Cyl b m) : Agree a b m :=
  agreeCyl (by rw [e];exact own _ _)

def strip (a : Real M) (m : N M) (y : Real M) := Agree a (pairPart y) m

theorem stripR (a : Real M) (m : N M) : Region M (strip a m) :=
  fun y => agreeD (RV.const _) (pairD y) (Num.const _)

theorem stripL (a : Real M) (m : N M) : Local (ev m) (strip a m) :=
  fun _ _ q p i h => (p i h).trans (pair_agree q (refl _) i h)

theorem strip_le (a : Real M) (m : N M) : size (strip a m) (ev m) ≤ pow m := by
  let f := fun w => Cyl (seedPart (sample w)) m
  have v : Inside f := graph_exists (cylD (seedD (sampleD (Num.norm (V.root _)))) (Num.const _))
  apply (size_card (stripR _ _) _).le (level_count _) v (fun _ _ => ⟨_,rfl⟩)
  rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩ e
  have t (z : Real M) : Cyl (seedPart z) m = f (Cyl z (ev m)) :=
    cyl_eq (seed_agree (agreeCyl (sample_mem _)) (refl _))
  exact cyl_eq (combine_agree (m:=m) (fun i r => (hx i r).symm.trans (hy i r))
    (from_word ((t _).trans (e.trans (t _).symm))))

theorem strip_cap (a : Real M) (q : ev m ≤ n) : stretch (size (strip a m) n) m ≤ pow n := by
  obtain ⟨d,rfl⟩ := apart q
  rw [size_scale (stripR _ _) (stripL _ _),stretch_swap,pow,stretch_assoc,ev,stretch_assoc]
  exact stretch_mono _ (stretch_mono _ (strip_le _ _))

theorem product_lower {P Q : Real M → Prop} (p : Region M P) (q : Region M Q)
    (a : Real M) (u : ∀ y, P y → Q (join a y)) (m : N M) :
    size P m ≤ size Q (ev m) := by
  let f := fun w => Cyl (join a (sample w)) (ev m)
  have v : Inside f := graph_exists (cylD ((RV.const _).join (sampleD (Num.norm (V.root _))))
    (Num.const _))
  have t (y : Real M) : f (Cyl y m) = Cyl (join a y) (ev m) := by
    symm
    apply cyl_eq
    apply combine_agree
    · rw [pair_join,pair_join];exact fun _ _ => rfl
    rw [seed_join,seed_join];exact agreeCyl (sample_mem _)
  apply (size_card p _).le (size_card q _) v
  · rintro _ ⟨x,rfl,hx⟩
    exact ⟨_,t _,u x hx⟩
  rintro _ _ ⟨x,rfl,_⟩ ⟨y,rfl,_⟩ e
  have s := seed_agree (from_word ((t _).symm.trans (e.trans (t _)))) (refl _)
  rw [seed_join,seed_join] at s
  exact cyl_eq s

end FirstJump.Majorants.Internal
