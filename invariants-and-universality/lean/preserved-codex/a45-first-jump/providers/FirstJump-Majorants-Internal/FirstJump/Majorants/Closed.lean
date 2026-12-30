import FirstJump.Majorants.Mean
/-! Closedness uses only positive predicates on the canonical chart and finite
prefixes of b. The condition works for noncanonical bracket names as well. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Consumer Chart Rounding Energy Cubical
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {X Y : Γ → Real M}
variable {m n x y z w a c h d l r s t p q : N M} {E b U Z α β : Real M} {f g : Fn M}

variable {lev : Fn M} {u₀ v₀ k₀ i₀ : N M}

def Adherent (S : Real M → Fn M → Prop) (b : Real M) (g : Fn M) :=
  ∀ l, ∃ b' g', S b' g' ∧ Agree b b' l ∧ Reads (Chart.record g) (Chart.record g') l

def IsClosed (S : Real M → Fn M → Prop) :=
  ∀ b g, Brackets g → Cube g → Adherent S b g → S b g

theorem lower_iff (v : Brackets g) (i a d : N M) :
    Lower g i a d ↔ ¬BoundAt (Chart.record g) (coordinate i) 0 a d := by
  rw [Rounding.gt_iff v]
  exact ⟨fun b ⟨p,u⟩ => nlt (b p) u,fun b p => (total _ _).resolve_right (fun u => b ⟨_,u⟩)⟩

theorem upper_iff (v : Brackets g) (i a d : N M) :
    Upper g i a d ↔ ¬BoundAt (Chart.record g) (coordinate i) 1 a d := by
  rw [Rounding.lt_iff v]
  exact ⟨fun b ⟨p,u⟩ => nlt (b p) u,fun b p => (total _ _).resolve_right (fun u => b ⟨_,u⟩)⟩

def scope (g : Fn M) (i t : N M) :=
  let a := pred (lo (g (cp i t)))
  let c := S (hi (g (cp i t)))
  S (plus (compareAt (coordinate i) 1 a t) (compareAt (coordinate i) 0 c t))

theorem read_scope (u : Brackets g) (i t : N M) :
    ∀ {f : Fn M}, Brackets f → Reads (Chart.record g) (Chart.record f) (scope g i t) →
      lo (g (cp i t)) ≤ hi (f (cp i t)) ∧ lo (f (cp i t)) ≤ hi (g (cp i t)) := by
  let a := pred (lo (g (cp i t)))
  let c := S (hi (g (cp i t)))
  let j := compareAt (coordinate i) 1 a t
  let k := compareAt (coordinate i) 0 c t
  intro f v r
  constructor
  · rcases casesN (lo (g (cp i t))) with e|⟨b,e⟩
    · rw [e];exact zle _
    have y : a = b := by unfold a;rw [e,pred_s]
    have d : BoundAt (Chart.record g) (coordinate i) 1 a t :=
      (Rounding.lt_iff u _ _ _).mpr ⟨t,stretch_lt _ (by rw [y,e];exact next _)⟩
    obtain ⟨p,w⟩ := (Rounding.lt_iff v i a t).mp (r j (ltS.mpr (leP _ _)) d)
    rw [e]
    apply Sle.mpr
    rw [← y]
    exact (split_lt _ _).resolve_right (fun h =>
      nlt (ll (v.coherent i p t) (stretch_mono _ h)) w)
  have d : BoundAt (Chart.record g) (coordinate i) 0 c t :=
    (Rounding.gt_iff u _ _ _).mpr ⟨t,stretch_lt _ (next _)⟩
  obtain ⟨p,w⟩ := (Rounding.gt_iff v i c t).mp (r k (ltS.mpr (leQ _ _)) d)
  apply ltS.mp
  exact (split_lt _ _).resolve_right (fun h =>
    nlt (ll (stretch_mono _ h) (v.coherent i t p)) w)

theorem read_overlap (u : Brackets g) (i t : N M) :
    ∃ l, ∀ {f : Fn M}, Brackets f → Reads (Chart.record g) (Chart.record f) l →
      lo (g (cp i t)) ≤ hi (f (cp i t)) ∧ lo (f (cp i t)) ≤ hi (g (cp i t)) :=
  ⟨_,read_scope u i t⟩

theorem close_above (u : Brackets g) (v : Brackets f)
    (h : lo (g (cp i₀ t)) ≤ hi (f (cp i₀ t))) (p : N M) :
    stretch (lo (g (cp i₀ p))) t ≤
      plus (stretch (lo (f (cp i₀ t))) p) (stretch (slack M) p) := by
  rw [← stretch_add]
  apply ll (u.coherent i₀ p t)
  apply stretch_mono
  apply ll (u.narrow _ _)
  apply ll (monoS (ll h (v.narrow _ _)))
  rw [slack,ev,show (1:N M) = S 0 from rfl,ps,p0,ps,ps,p0]
  exact refl _

theorem close_below (u : Brackets g) (v : Brackets f)
    (h : lo (f (cp i₀ t)) ≤ hi (g (cp i₀ t))) (p : N M) :
    stretch (hi (f (cp i₀ t))) p ≤
      plus (stretch (hi (g (cp i₀ p))) t) (stretch (slack M) p) := by
  apply ll (stretch_mono _ (v.narrow _ _))
  apply ll (stretch_mono _ (monoS (ll h (u.narrow _ _))))
  rw [up_unit,up_unit,add_assoc,slack_tick]
  exact monoL _ (u.coherent _ _ _)

theorem error_pair (p : N M) :
    plus (stretch (slack M) p) (stretch (slack M) p) ≤ errorAt p 0 := by
  rw [← stretch_add,errorAt,stretch_zero]
  exact stretch_mono _ (.inr (next _))

theorem keep_sum (v : Brackets g)
    (e : ∀ l, ∃ f, Brackets f ∧ Reads (Chart.record g) (Chart.record f) l ∧ SumLe f i₀ u₀ v₀ k₀) :
    SumLe g i₀ u₀ v₀ k₀ := by
  intro p
  let t := probeDepth p 0
  obtain ⟨a,r⟩ := read_overlap v i₀ t
  obtain ⟨b,s⟩ := read_overlap v u₀ t
  obtain ⟨c,u⟩ := read_overlap v v₀ t
  obtain ⟨d,w⟩ := read_overlap v k₀ t
  obtain ⟨f,y,z,m⟩ := e (plus (plus a b) (plus c d))
  have h := leP (plus a b) (plus c d)
  have j := leQ (plus a b) (plus c d)
  have left := sum_mono (close_above v y (r y (smaller z (ll (leP _ _) h))).1 p)
    (close_above v y (s y (smaller z (ll (leQ _ _) h))).1 p)
  have right := sum_mono (close_below v y (u y (smaller z (ll (leP _ _) j))).2 p)
    (close_below v y (w y (smaller z (ll (leQ _ _) j))).2 p)
  rw [add_swap,← stretch_add,← stretch_add] at left right
  apply (total _ _).resolve_right
  intro bad
  exact nlt (stretch_mono p (m t)) (keep_strict bad (error_small p 0)
    (ll right (monoR _ (error_pair p))) (ll left (monoR _ (error_pair p))))

theorem family_closed (E : Real M) (lev : Fn M) : IsClosed (Family E lev) := by
  intro b g v u e
  refine ⟨v,u,?_,?_,?_⟩
  · intro h a x y m r s i j
    constructor
    · apply keep_sum v
      intro l
      obtain ⟨_,_,q,_,d⟩ := e l
      exact ⟨_,q.valid,d,(q.coherent _ _ _ _ _ r s i j).1⟩
    apply keep_sum v
    intro l
    obtain ⟨_,_,q,_,d⟩ := e l
    exact ⟨_,q.valid,d,(q.coherent _ _ _ _ _ r s i j).2⟩
  · intro h
    apply (upper_iff v _ _ _).mpr
    intro r
    let i := compareAt (coordinate (slot h (Listing.blank M) 0)) 1 1 (lev h)
    obtain ⟨_,_,q,_,d⟩ := e (S i)
    exact (upper_iff q.valid _ _ _).mp (q.root _) (d i (next _) r)
  intro h a m n t
  apply (lower_iff v _ _ _).mpr
  intro r
  let i := compareAt (coordinate (slot h a m)) 0 (mass E b (Chart.record g) h n a m) n
  obtain ⟨l,w⟩ := persistent (E:=E) (b:=b) (h:=h) n
  obtain ⟨b',f,q,d,y⟩ := e (plus l (S i))
  have s := mass_mono (refl n) (w (d.mono (leP _ _)) (smaller y (leP _ _))) a t
  have p := q.dominates h a m n t
  exact (lower_iff q.valid _ _ _).mp
    (fun j => ll (stretch_mono j (cancel_stretch s)) (p j)) (y i (tll (next _) (leQ _ _)) r)

end FirstJump.Majorants.Internal
