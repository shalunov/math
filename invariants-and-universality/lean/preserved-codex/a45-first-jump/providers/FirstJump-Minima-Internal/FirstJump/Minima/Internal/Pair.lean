import FirstJump.Minima.Internal.Count
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
open Classical Computes RR.Internal
set_option maxHeartbeats 3400000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {o a b c d f : Fn M}
variable {x y z r m U V W : Real M} {i j k n t s w : N M}

abbrev PairFamily (M : Model.{u}) := N M → N M → Real M → Real M → Prop

structure PairStages (y : Real M) (P : PairFamily M) : Prop where
  localAt : ∀ j n x y z r, Agree x y n → Agree z r n → P j n x z → P j n y r
  grow : ∀ j s n, s ≤ n → ∀ x z, P j s x z → P j n x z
  program : Check (bit y) (fun i => P (lo i) (lo (hi i))
     (sample (lo (hi (hi i)))) (sample (hi (hi (hi i)))))

def Paid (P : PairFamily M) :=
  ∀ j n, stretch (size (interleave (P j n)) (ev n)) (S j) ≤ pow (ev n)

def PairRandom (y x z : Real M) :=
  ∀ P : PairFamily M, PairStages y P → Paid P → ∃ j, ∀ n, ¬ P j n x z

variable {P : PairFamily M}

theorem PairStages.onSamples (g : PairStages y P) (u : Computes (bit y) a)
    (v : Computes (bit y) b) (p : Computes (bit y) c) (q : Computes (bit y) d) :
    Check (bit y) (fun i => P (a i) (b i) (sample (c i)) (sample (d i))) := by
  simpa only [lo_cp,hi_cp] using g.program.pre (u.pair (v.pair (p.pair q)))

theorem PairStages.exact (g : PairStages y P) (j n : N M) (x z : Real M) :
    P j n (sample (Cyl x n)) (sample (Cyl z n)) ↔ P j n x z := by
  have e := agreeCyl (sample_mem (Cyl x n))
  have t := agreeCyl (sample_mem (Cyl z n))
  exact ⟨g.localAt _ _ _ _ _ _ (fun _ h => (e _ h).symm) (fun _ h => (t _ h).symm),
    g.localAt _ _ _ _ _ _ e t⟩

theorem PairStages.defined (g : PairStages y P) {I J : Γ → N M} {X Y : Γ → Real M}
    (i : Num A I) (j : Num A J) (x : RV A X) (z : RV A Y) :
    D A (fun a => P (I a) (J a) (X a) (Y a)) := by
  have h := g.program.localPred (i.cp (j.cp ((cylD x j).cp (cylD z j))))
  simp only [lo_cp,hi_cp] at h
  exact h.congr fun _ => g.exact _ _ _ _

theorem PairStages.grid (g : PairStages y P) (j n : N M) : GridAt n (P j n) :=
  ⟨g.localAt _ _,fun x z => g.defined (Num.const _) (Num.const _) x z⟩

theorem PairStages.check (g : PairStages y P) {X Z : N M → Real M}
    (u : Computes (bit y) a) (v : Computes (bit y) b)
    (x : Accessible (bit y) X) (z : Accessible (bit y) Z) :
    Check (bit y) (fun i => P (a i) (b i) (X i) (Z i)) :=
  (g.onSamples u v (x.cylinder v) (z.cylinder v)).congr fun _ => g.exact _ _ _ _

theorem PairStages.mono (g : PairStages y P) (d : TLe y x) : PairStages x P :=
  ⟨g.localAt,g.grow,Computes.trans d g.program⟩

def pack (P : PairFamily M) (j n : N M) (r : Real M) :=
  ∃ i, i < S n ∧ ev i ≤ n ∧ interleave (P j i) r

theorem PairStages.packStages (g : PairStages y P) : Stages y (pack P) := by
  constructor
  · rintro j n x z h ⟨i,l,c,p⟩
    exact ⟨i,l,c,(g.grid j i).unaryL _ _ (h.mono c) p⟩
  · rintro j s n l x ⟨i,t,c,p⟩
    exact ⟨i,ltS.mpr (ll (ltS.mp t) l),ll c l,p⟩
  unfold pack
  apply checkSome _ ident.right.left.succ
  have u := sampleAccess (o:=bit y) ident.left.right.right
  exact (Check.le (ident.right.add ident.right) ident.left.right.left).both
    (g.check ident.left.left ident.right u.even u.odd)

theorem PairStages.pass (g : PairStages y P) (b : Paid P) (u : MartinLof y (join x z)) :
    ∃ j, ∀ n, ¬P j n x z := by
  have pay (j n : N M) : stretch (size (pack P j n) n) (S j) ≤ pow n := by
    have t := g.packStages
    obtain ⟨U,_,_,e⟩ := t.realize
    have r : Region M (pack P j n) := by
      rw [show pack P j n = stage U j n from funext fun w => propext (e _ _ _).symm]
      exact stageR _ _ _
    have sub (w : Real M) : pack P j n w → interleave (P j n) w :=
      fun ⟨i,l,_,p⟩ => g.grow j i n (ltS.mp l) _ _ p
    have q := size_mono r (g.grid j n).unary (plus n n) sub
    rw [size_scale r (t.localAt _ _)] at q
    have v := ll (stretch_mono (S j) q) (b j n)
    rw [stretch_swap] at v
    rw [ev,show pow (plus n n) = stretch (pow n) n from stretch_assoc 1 n n] at v
    exact cancel_stretch v
  obtain ⟨j,h⟩ := g.packStages.pass pay u
  refine ⟨j,fun n p => h (ev n) ⟨n,ltS.mpr (leP _ _),refl _,?_⟩⟩
  simpa only [interleave,even_join,odd_join] using p

theorem pair_of_join (u : MartinLof y (join x z)) : PairRandom y x z :=
  fun _ g b => g.pass b u

def turn (r : Real M) := join (oddPart r) (evenPart r)

theorem turnD {X : Γ → Real M} (t : RV A X) : RV A (fun i => turn (X i)) :=
  (oddD t).join (evenD t)

theorem turnAgree (h : Agree x y (ev n)) : Agree (turn x) (turn y) (ev n) :=
  inter_agree (split_agree h).2 (split_agree h).1

@[simp] theorem turn_turn (x : Real M) : turn (turn x) = x := by
  simp only [turn,even_join,odd_join,join_parts]

theorem PairRandom.swap (h : PairRandom y x z) : PairRandom y z x := by
  intro P g b
  let Q := fun j n x z => P j n z x
  have t : PairStages y Q :=
    ⟨fun j n _ _ _ _ u v => g.localAt j n _ _ _ _ v u,
     fun j s n l _ _ => g.grow j s n l _ _,
     g.onSamples ident.left ident.right.left ident.right.right.right ident.right.right.left⟩
  apply h Q t
  intro j n
  let f := fun w => Cyl (turn (sample w)) (ev n)
  have c : Inside f := graph_exists
    (cylD (turnD (sampleD (Num.norm (IU823FO.V.root M)))) (Num.const _))
  apply ll _ (b j n)
  apply stretch_mono
  apply (size_card (t.grid _ _).unary _).le (size_card (g.grid _ _).unary _) c
  · intro i p
    refine ⟨_,rfl,?_⟩
    have d := ((slice_iff (t.grid _ _).unaryL _).mp p).2
    simpa only [interleave,turn,Q,even_join,odd_join] using d
  intro i k p q e
  have a := (slice_iff (t.grid _ _).unaryL _).mp p
  have v := (slice_iff (t.grid _ _).unaryL _).mp q
  apply canonical_agree a.1 v.1
  have u : Agree (turn (sample i)) (turn (sample k)) (ev n) :=
    agreeCyl (by unfold f at e;rw [e];exact own _ _)
  simpa only [turn_turn] using turnAgree u

end FirstJump.Minima.Internal
