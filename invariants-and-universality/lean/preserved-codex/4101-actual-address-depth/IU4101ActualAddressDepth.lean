import IU4101DepthSort

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101NumericBorel IU4101ActualRankQueries IU4101LimitLocation IU4101FrozenAncestors
open IU4101PhysicalConeAction IU4101ConeSupport IU4101SubtreeWordSwap IU4101FiniteTreeExtension
open IU4101OrderedTemporaryCompletion IU4101SingleMatching IU4101SingleTreeDock IU4102.Native Classical
noncomputable section
namespace IU4101ActualAddressDepth
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

def atDepth (a L i : M.obj) (n : N M) :=
  ∃ t, M.mem t a ∧ IU4102.rel L t n.v i

theorem at_depth_code (a L : M.obj) {i : Γ → M.obj} {n : Γ → N M} (di : V A i) (dn : Num A n) :
    IU823FO.D A (fun s => atDepth a L (i s) (n s)) := by
  apply IU823FO.D.ex
  let t := V.last A
  apply (t.mem (V.const a)).and
  apply IU823FO.D.ex
  let f := V.last A.up
  exact (((t.up.ord f).mem (V.const L)).congr (fun _ => (val_iff _ _ _).symm)).and
    (((dn.up.up.v.ord di.up.up).mem f).congr (fun _ => (val_iff _ _ _).symm))

def depth (a L i : M.obj) := pick 0 (atDepth a L i)

theorem depth_code (a L : M.obj) {i : Γ → M.obj} (di : V A i) :
    Num A (fun s => depth a L (i s)) :=
  Num.pick (at_depth_code a L di.up (Num.norm (V.last A)))

theorem depth_read {a L W t i : M.obj} (trees : AddressTrees M.omega a L W)
    (ta : M.mem t a) {n : N M} (ni : IU4102.rel L t n.v i) : depth a L i = n := by
  unfold depth
  exact pick_spec (p:=atDepth a L i) ⟨t,ta,ni⟩ (fun j ⟨u,ua,e⟩ =>
    N.ext (trees.spaced.noOverlap u t j.v n.v i ua ta e ni).2)

def key (P : RawPlan M) (L : M.obj) (e : N M) := depth P.a L (rank P.I (lo (lo e)))

theorem key_code (P : RawPlan M) (L : M.obj) : MapCode (key P L) :=
  fun d => depth_code P.a L (rank_code (V.const P.I) d.lo.lo)

theorem exact_parent_exists {P : RawPlan M} {L W t i : M.obj}
    (trees : AddressTrees M.omega P.a L W) (ta : M.mem t P.a)
    (d : N M) (di : IU4102.rel L t d.v i) (k : N M) (nz' : d ≠ 0) :
    ∃ (e : N M) (j : M.obj) (m : N M), d = S e ∧ IU4102.rel L t e.v j ∧ M.mem j P.a ∧
      PhysicalParent M.omega P.a L W i k.v j m.v := by
  rcases casesN d with e|⟨e,es⟩
  · exact (nz' e).elim
  subst d
  have lat := di
  obtain ⟨f,tf,_⟩ := di
  have lt := (IU4103.typed trees.ladders.1 tf).1.2
  obtain ⟨j,ej⟩ := (trees.spaced.omegaSlots t ta lt e.v).mpr e.ok
  have jb := trees.height.1 _ ta _ (ladderRankBelow trees.ladders ej)
  have gq := (slot_word_read trees ta lat k).1
  let q := slotWord W i k
  let p := initial q (S e)
  have vp := (slot_word_read trees ta lat k).2
  have gp := (initial_read gq (le_of_lt (next (S e)))).1
  obtain ⟨b,ib,_,_,_⟩ := trees.words.slots t (S e).v i (S (S e)).v ta lat (original_succ (S e))
  obtain ⟨c,jc,gc,_,_⟩ := trees.words.slots t e.v j (S e).v ta ej (original_succ e)
  have cm := legal_read_old gc gp
  let m : N M := ⟨read M c p,(IU4103.typed gc cm).2⟩
  rw [word_bank_read trees.words ib] at vp
  exact ⟨e,j,m,rfl,ej,jb,(S e).v,e.v,q,p,b,c,
    ⟨t,ta,(S e).ok,e.ok,original_succ e,lat,ej⟩,ib,vp,initial_past gq (le_of_lt (next _)),jc,cm⟩

theorem physical_parent_is_ancestor {P : RawPlan M} {L W t i j : M.obj}
    (trees : AddressTrees M.omega P.a L W) (ta : M.mem t P.a)
    {d e k m : N M} (de : d = S e)
    (di : IU4102.rel L t d.v i) (ej : IU4102.rel L t e.v j)
    (p : PhysicalParent M.omega P.a L W i k.v j m.v) :
    DescendsThrough L W t j e m i k := by
  obtain ⟨n,h,nv⟩ := read_physical_parent trees ta di p
  have same := (trees.spaced.noOverlap t t n.v e.v j ta ta h ej).2
  have eN : n = e := N.ext same
  subst n
  refine ⟨d,di,?_,?_⟩
  · rw [de]
    exact le_of_lt (next e)
  · rwa [←de]

/-- A same-depth descendant is the original vertex itself, not
an extra ancestor. Strictly earlier ancestors are detected by the
actual internal address depth. -/
theorem descend_cases {P : RawPlan M} {L W t i : M.obj}
    (trees : AddressTrees M.omega P.a L W) (ta : M.mem t P.a)
    {n h b k : N M}
    (nh : IU4102.rel L t n.v (rank P.I h))
    (desc : DescendsThrough L W t (rank P.I h) n b i k) :
    n < depth P.a L i ∨ (i = rank P.I h ∧ k = b) := by
  obtain ⟨d,di,lt|lt,v⟩ := desc
  · subst d
    have ei : i = rank P.I h := ladderRankUnique trees.ladders di nh
    subst i
    have ⟨g,gv⟩ := slot_word_read trees ta nh k
    have e : initial (slotWord W (rank P.I h) k) (S n) = slotWord W (rank P.I h) k := by
      apply IU4101TargetRows.old_graph_eq_read P.H
        (initial_read g (show S n ≤ S n from .inl rfl)).1 g
      intro j hj
      let z : N M := ⟨j,IU311Internal.bounded_nat (S n) j hj⟩
      exact (initial_read g (show S n ≤ S n from .inl rfl)).2 z hj
    rw [e] at v
    obtain ⟨f,hf,gf,_,_⟩ := trees.words.slots t n.v (rank P.I h) (S n).v ta nh (original_succ n)
    rw [word_bank_read trees.words hf] at gv v
    exact .inr ⟨rfl,N.ext (IU4103.unique gf gv v)⟩
  · exact .inl ((depth_read trees ta di).symm ▸ lt)

end IU4101ActualAddressDepth
