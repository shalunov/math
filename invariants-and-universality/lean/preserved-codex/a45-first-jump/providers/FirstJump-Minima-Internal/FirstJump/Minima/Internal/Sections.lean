import FirstJump.Minima.Internal.Pair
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

variable {P : PairFamily M}

/-- The horizontal and vertical budgets multiply exactly at this index. -/
def atLevel (k i : N M) := plus (plus k (S i)) (S i)

def exceptional (P : PairFamily M) (k n : N M) (x : Real M) :=
  ∃ i, i < n ∧ heavy n (S i) (P (atLevel k i) n) x

theorem PairStages.counts (g : PairStages y P) (j : Computes (bit y) a)
    (n : Computes (bit y) b) (x : Computes (bit y) c) :
    Computes (bit y) (fun i => size (P (a i) (b i) (sample (c i))) (b i)) := by
  apply countLevelPC (T:=fun i => slice (P (a i) (b i) (sample (c i))) (b i)) _ n
    (fun _ _ ⟨r,e,_⟩ => ⟨r,e⟩)
  exact ((levelPC (n.ap ident.left) ident.right).both
    (g.onSamples (j.ap ident.left) (n.ap ident.left) (x.ap ident.left) ident.right)).congr
    fun _ => (slice_iff ((g.grid _ _).rowL _) _).symm

theorem PairStages.heavier (g : PairStages y P) (v : s ≤ n)
    (h : heavy s w (P j s) x) : heavy n w (P j n) x := by
  obtain ⟨d,rfl⟩ := apart v
  have t := g.grid j s
  have a := size_mono (t.row x) ((g.grid j (plus s d)).row x) (plus s d) (g.grow _ _ _ v x)
  rw [size_scale (t.row x) (t.rowL x)] at a
  have b := stretch_lt d h
  rw [stretch_swap _ w d] at b
  exact tll (show pow (plus s d) < _ by
    rw [show pow (plus s d) = stretch (pow s) d from stretch_assoc 1 s d]
    exact b) (stretch_mono w a)

theorem PairStages.exception (g : PairStages y P) : Stages y (exceptional P) := by
  constructor
  · rintro k n x z a ⟨i,l,h⟩
    exact ⟨i,l,(g.grid _ n).heavyL _ _ _ a h⟩
  · rintro k s n l x ⟨i,t,h⟩
    exact ⟨i,tll t l,g.heavier l h⟩
  unfold exceptional
  apply checkSome _ ident.right.left
  have f := (ident.left.left.add ident.right.succ).add ident.right.succ (o:=bit y)
  exact Check.lt (shiftPC (kon 1) ident.left.right.left)
    (shiftPC (g.counts f ident.left.right.left ident.left.right.right) ident.right.succ)

theorem PairStages.paidException (g : PairStages y P) (b : Paid P) (k n : N M) :
    stretch (size (exceptional P k n) n) (S k) ≤ pow n := by
  let H := fun i => heavy n (S i) (P (atLevel k i) n)
  let F := fun i => slice (H i) n
  have each (i) : stretch (count (F i)) (plus (S k) (S i)) ≤ pow n := by
    apply (g.grid (atLevel k i) n).markov
    rw [sp,sp]
    exact b _ _
  have seq : SeqDef M F := by
    intro Γ A i j a w
    apply D.exR
    let r := RV.view (IU823FO.V.last A)
    apply (w.up.eq (cylD r (Num.const _))).and
    apply (Num.const _).lt
    apply stretchD _ a.up.s
    apply countD (A:=A.up) (P:=fun z => slice (P (atLevel k (i z.1)) n (view M z.2)) n)
    apply D.exR
    let v := RV.view (IU823FO.V.last A.up.up)
    exact ((Num.norm (IU823FO.V.last A.up)).up.eq (cylD v (Num.const _))).and
      (g.defined (((Num.const k).add a.up.up.up.s).add a.up.up.up.s)
        (Num.const _) r.up.up v)
  have sub (i w) (p : F i w) : Level n w := ⟨p.choose,p.choose_spec.1⟩
  obtain ⟨U,_,_,e⟩ := g.exception.realize
  have r : Region M (exceptional P k n) := by
    rw [show exceptional P k n = stage U k n from funext fun x => propext (e _ _ _).symm]
    exact stageR _ _ _
  apply ll _ (geom_sum seq sub each n)
  apply stretch_mono
  apply (size_card r n).subset (rows_card seq sub n)
  rintro w ⟨a,t,i,l,h⟩
  exact ⟨i,l,a,t,h⟩

/-- One avoided horizontal level gives all vertical levels under one
program. Both level indices range over the internal natural numbers. -/
theorem pair_of_random (u : MartinLof y x) (v : MartinLof (join y x) z) :
    PairRandom y x z := by
  intro P g b
  obtain ⟨k,m⟩ := g.exception.pass (g.paidException b) u
  let Q := fun i n => P (atLevel k i) n x
  have p : Stages (join y x) Q := by
    constructor
    · exact fun i n => (g.grid _ n).rowL _
    · exact fun i s n l => g.grow _ s n l x
    have t : Accessible (bit (join y x)) (fun _ => x) :=
      Computes.ap (join_r y x) ident.right
    exact (g.mono (join_l y x)).check (((kon k).add ident.left.succ).add ident.left.succ)
      ident.right.left t (sampleAccess ident.right.right)
  have q (i n) : stretch (size (Q i n) n) (S i) ≤ pow n := by
    apply (total _ _).resolve_right
    intro a
    exact m (plus n (S i)) ⟨i,tll (next _) (leQ _ _),
      g.heavier (j:=atLevel k i) (x:=x) (w:=S i) (leP _ _) a⟩
  obtain ⟨i,h⟩ := p.pass q v
  exact ⟨atLevel k i,h⟩

end FirstJump.Minima.Internal
