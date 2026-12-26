import MixedLinks
/-! A local embedding can be read on arbitrary equivalent graph names.
The ambient matching is itself an internal relation, including when a
different relation is needed on every member of an antichain. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Internal
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {J K : Type u} {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "V" => DeltaCount.Stage r
local notation "L" => (ordLabel r.ord)
local notation "M" => BooleanSimpleGraph B V
variable {c d : PosetRO P}


variable {m : Mode r} {a b : PosetRO P}
variable {U D T H E x y z w R : Name (PosetRO P)}


structure Evidence (m : Mode r) (U D T H E : N) where
  a : B
  X : Graph P r
  Y : Graph P r
  map : N
  valid : Witness m a X Y map
  box : B
  bound : box ≤ X.zone
  sub : box ≤ a
  src : box ≤ beq U X.vertices
  sourceEdges : box ≤ beq D X.edges
  dst : box ≤ beq T Y.vertices
  targetEdges : box ≤ beq H Y.edges
  eq : box ≤ beq E map

def truth (m : Mode r) (U D T H E : N) : B :=
  ⨆ e : Evidence m U D T H E, e.box

theorem Patch.targets {F : Family r J d} (u : Patch P m) (z E : N) :
    ∃ U D T H : N, u.result F z E ≤ beq u.name (pair U D) ∧
      u.result F z E ≤ mem (pair z (pair T H)) F.relation ∧
      u.result F z E ≤ truth m U D T H E := by
  let U := mix u.mask (fun i => (u.x i).vertices)
  let D := mix u.mask (fun i => (u.x i).edges)
  have eU (i : u.I) : u.mask i ≤ beq U (u.x i).vertices := mix_at _ _ u.apart i
  have eD (i : u.I) : u.mask i ≤ beq D (u.x i).edges := mix_at _ _ u.apart i
  obtain ⟨T,H,h⟩ := selectTwo (fun v g => mem (pair z (pair v g)) F.relation)
    (fun v g v' g' b hb ev eg =>
      transport (pair_congr (same _ _) (pair_congr (flipEq ev) (flipEq eg))) (same _ _) hb)
  have bd : u.result F z E ≤ d := by
    unfold result answers
    refine iSup_le fun i => inf_le_right.trans (iSup_le fun w => ?_)
    exact inf_le_left.trans (inf_le_left.trans (w.atIndex.trans (F.idx.bound w.i)))
  have rel := ((le_inf bd (u.result_mem z E)).trans (F.law.total z)).trans h
  refine ⟨U,D,T,H,?_,rel,?_⟩
  · exact iSup_le fun i => inf_le_left.trans (chain (u.name_eq i)
      (flipEq (pair_congr (eU i) (eD i))))
  · refine casesOnJoin (show u.result F z E ≤ ⨆ i, u.mask i ⊓ answers m F (u.x i) z E
      from le_rfl) fun i b hb hi => ?_
    unfold answers at hi
    refine casesOnJoin (hi.trans inf_le_right) fun w c hc hw => ?_
    have mask := hc.trans (hi.trans inf_le_left)
    have ix := hw.trans (inf_le_left.trans inf_le_right)
    have act := hw.trans (inf_le_left.trans inf_le_left)
    have atI := act.trans w.atIndex
    have app := transport (pair_congr ix (same _ _)) (same _ _) (hc.trans (hb.trans rel))
    have val := (le_inf (le_inf (le_inf (atI.trans (F.idx.bound _)) (atI.trans (F.idx.member _)))
      app) (atI.trans (F.read _))).trans (F.law.single _ _ _)
    rw [canonicalPair_beq_eq] at val
    let X := u.x i
    let Y := F.values w.i
    let ev : Evidence m U D T H E :=
      ⟨w.a,X,Y,w.E,w.valid,c,mask.trans ((u.sub i).trans (u.legal i).1),act,mask.trans (eU i),mask.trans (eD i),
        val.trans inf_le_left,val.trans inf_le_right,hw.trans inf_le_right⟩
    exact le_iSup_of_le ev le_rfl

theorem Evidence.support (e : Evidence m U D T H E) :
    Supported e.a e.X e.Y (rows e.X e.Y e.a e.map) := fun _ _ => inf_le_left

theorem truth_total (h : a ≤ truth m U D T H E) (hx : a ≤ mem x U) :
    a ≤ ⨆ y, mem y T ⊓ mem (pair x y) E := by
  refine casesOnJoin h fun e b hb he => ?_
  have idx := le_inf (he.trans e.bound)
    (transport (same _ _) (he.trans e.src) (hb.trans hx))
  rw [e.X.pts.exactMem] at idx
  refine casesOnJoin idx fun i c hc hi => ?_
  have row := (le_inf (hc.trans (he.trans e.sub)) (hi.trans inf_le_left)).trans
    (e.valid.2.1 i)
  refine casesOnJoin row fun j t ht hj => le_iSup_of_le (e.Y.pts.val j) ?_
  have sub := ht.trans (hc.trans he)
  exact le_inf (transport (same _ _) (flipEq (sub.trans e.dst))
    (hj.trans (inf_le_left.trans (inf_le_right.trans (e.Y.pts.member j)))))
    (transport (pair_congr (flipEq (ht.trans (hi.trans inf_le_right))) (same _ _))
      (flipEq (sub.trans e.eq)) (hj.trans inf_le_right))

theorem truth_inj (m : Mode r) (U D T H E : N) : OneOne (truth m U D T H E) E := by
  intro a ha x y z w hx hz
  have step (e : Evidence m U D T H E) (b : B) (hb : b ≤ a) (he : b ≤ e.box) :
      b ≤ beq x z ↔ b ≤ beq y w :=
    one_one e.valid.1 e.support e.valid.2.2.unique e.valid.2.2.inj b (he.trans e.sub)
      x y z w (transport (same _ _) (he.trans e.eq) (hb.trans hx))
        (transport (same _ _) (he.trans e.eq) (hb.trans hz))
  exact ⟨fun h => casesOnJoin ha fun e b hb he => (step e b hb he).mp (hb.trans h),
    fun h => casesOnJoin ha fun e b hb he => (step e b hb he).mpr (hb.trans h)⟩

theorem truth_signs (h : a ≤ truth m U D T H E) (hx : a ≤ mem (pair x y) E)
    (hz : a ≤ mem (pair z w) E) :
    (a ≤ mem (pair x z) D ↔ a ≤ mem (pair y w) H) ∧
    (m.iso → ∀ n, a ≤ walk U D n x z ↔ a ≤ walk T H n y w) := by
  have step (g : B → Prop) (down : ∀ {c d : B}, c ≤ d → g d → g c)
      (goal : B) (hg : g a)
      (ht : ∀ b : B, b ≤ a → g b → (b ≤ mem (pair x z) D ↔ b ≤ mem (pair y w) H) →
        (m.iso → ∀ n, b ≤ walk U D n x z ↔ b ≤ walk T H n y w) → b ≤ goal) : a ≤ goal := by
    refine casesOnJoin h fun e b hb he => ?_
    have e₁ := transport (same _ _) (he.trans e.eq) (hb.trans hx)
    have e₂ := transport (same _ _) (he.trans e.eq) (hb.trans hz)
    refine pieces e.valid.1 e.support (he.trans e.sub) e₁ fun i j t ht' p =>
      pieces e.valid.1 e.support (ht'.trans (he.trans e.sub)) (ht'.trans e₂) fun k l s hs q => ?_
    have sub := hs.trans (ht'.trans he)
    have le := hs.trans (ht'.trans hb)
    obtain ⟨edge,dist⟩ := piece_signs (p.cut hs) q (sub.trans e.sub) e.valid.2.2
    have eD := sub.trans e.sourceEdges
    have eH := sub.trans e.targetEdges
    refine ht s le (down le hg) ⟨fun t => transport (same _ _) (flipEq eH)
      (edge.mp (transport (same _ _) eD t)),fun t => transport (same _ _) (flipEq eD)
      (edge.mpr (transport (same _ _) eH t))⟩ ?_
    intro iso n
    have eU := sub.trans e.src
    have eT := sub.trans e.dst
    exact ⟨fun t => walk_sub (flipEq eT) (flipEq eH) (same _ _) (same _ _) n
        ((dist iso n).mp (walk_sub eU eD (same _ _) (same _ _) n t)),
      fun t => walk_sub (flipEq eU) (flipEq eD) (same _ _) (same _ _) n
        ((dist iso n).mpr (walk_sub eT eH (same _ _) (same _ _) n t))⟩
  exact ⟨⟨fun t => step (· ≤ _) (fun l h => l.trans h) _ t (fun _ _ h e _ => e.mp h),
    fun t => step (· ≤ _) (fun l h => l.trans h) _ t (fun _ _ h e _ => e.mpr h)⟩,
    fun v n => ⟨fun t => step (· ≤ _) (fun l h => l.trans h) _ t
      (fun _ _ h _ e => (e v n).mp h),fun t => step (· ≤ _) (fun l h => l.trans h) _ t
      (fun _ _ h _ e => (e v n).mpr h)⟩⟩
end MixedBV.Internal
end
