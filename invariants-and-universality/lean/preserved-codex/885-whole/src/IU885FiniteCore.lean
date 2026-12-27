import IU885CoinBand
/-! Increasing finite-level cores of an open cover in the fixed binary chart. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open IU822Internal.DiagProb (openCantor)
variable {G E X Y c f U i j A B r T M' : M}

def Inside (f U i y : M) := ∀ z s, edge f z s → Agree i z y → s ∈ₘ U
def Core (f U i A : M) := ∀ y, y ∈ₘ A ↔ Tape y ∧ Inside f U i y

theorem core (f U i : M) : ∃ A, Core f U i A := by
  obtain ⟨A,q⟩ := separation (power ωₘ) (Inside f U i) (by iu884_formula)
  exact ⟨A,fun y => (q y).trans (and_congr power_spec Iff.rfl)⟩

theorem Core.band (h : Core f U i A) : ∃ D, D ∈ₘ power (power i) ∧ Band i D A := by
  apply Prefix.band
  refine ⟨fun _ j => ((h _).mp j).1,?_⟩
  intro x y hx ty t
  refine (h _).mpr ⟨ty,fun z s e a => ((h _).mp hx).2 _ _ e ?_⟩
  exact fun n v => (a n v).trans (t n v).symm

theorem Core.sub (h : Core f U i A) (k : Core f U j B) (s : Sub i j) : Sub A B := by
  intro x hx
  obtain ⟨u,v⟩ := (h x).mp hx
  exact (k _).mpr ⟨u,fun z t e a => v _ _ e (fun n m => a n (s n m))⟩

theorem Core.image (h : Core f U i A) (e : Image f A X) : Sub X U := by
  intro s t
  obtain ⟨x,hx,p⟩ := (e s).mp t
  exact ((h _).mp hx).2 _ _ p (fun _ _ => Iff.rfl)

theorem core_covers (g : BinaryChart c f) (v : openCantor U)
    (k : edge f X Y) (u : Y ∈ₘ U) :
    ∃ i, i ∈ₘ ωₘ ∧ ∀ A, Core f U i A → X ∈ₘ A := by
  obtain ⟨i,n,q⟩ := v.2 _ u
  have m := nat822.mp n
  refine ⟨i,m,fun A h => (h _).mpr ⟨power_spec.mp (g.bij.1.val k).1,?_⟩⟩
  intro z s e a
  exact q _ ((g.carrier _).mp (g.bij.1.val e).2) ((g.match_iff e k m).mp a)

def Rest (G f U X i Y : M) := ∃ A B, Core f U i A ∧ Back G A B ∧ IU845.Diff X B Y

theorem Rest.unique (a : Rest G f U X i Y) (b : Rest G f U X i T) : Y = T := by
  obtain ⟨A,B,h,r,e⟩ := a
  obtain ⟨A',B',h',r',e'⟩ := b
  obtain rfl : A = A' := ZF.ext fun y => (h y).trans (h' y).symm
  obtain rfl := back_unique r r'
  exact ZF.ext fun x => (e x).trans (e' x).symm

theorem Rest.decreases (g : MapOn G (power ωₘ) (power ωₘ))
    (a : Rest G f U X i Y) (b : Rest G f U X j T) (s : Sub i j) : Sub T Y := by
  obtain ⟨_,_,h,r,e⟩ := a
  obtain ⟨_,_,h',r',e'⟩ := b
  intro x v
  obtain ⟨k,w⟩ := (e' x).mp v
  exact (e x).mpr ⟨k,fun z => w (back_sub g r r' (h.sub h' s) _ z)⟩

variable {C g F R : M}

theorem rest_sequence (v : JointSeries C g F R) (j : MapOn G (power ωₘ) (power ωₘ))
    (t : ∀ x y, edge G x y → ReadBlocks R x y) (l : Bor X) (f U : M) :
    ∃ H, IU845.Graph H (fun i => i ∈ₘ ωₘ) Bor ∧ IU845.Decreasing H ∧
      ∀ i Y, edge H i Y → Rest G f U X i Y := by
  obtain ⟨E,d⟩ := event_set M
  obtain ⟨H,m,q⟩ := graph_of (a:=ωₘ) (b:=E) (Rest G f U X) (by iu884_formula) (by
    intro i hi
    obtain ⟨A,a⟩ := core f U i
    obtain ⟨_,_,w⟩ := a.band
    obtain ⟨B,b⟩ := back G A
    have Z := IU851.Join.host (model M)
    obtain ⟨Y,y⟩ := Z.hasDiff X B
    exact ⟨Y,(d _).mpr (IU845.Borel.diff (IU851.Join.sameOmega (model M)) l
      (pull_borel v j t (w.borel hi) b) Z y),A,B,a,b,y⟩)
    (fun _ _ _ _ a b => a.unique b)
  refine ⟨H,⟨?_,(graph845 m).2⟩,?_,fun _ _ a => ((q _ _).mp a).2⟩
  · intro p w
    obtain ⟨x,y,k,g',e⟩ := m.1 _ w
    exact ⟨x,y,k,(d _).mp g',e⟩
  intro i k A B s a b
  obtain ⟨_,x⟩ := (q _ _).mp a
  obtain ⟨hk,y⟩ := (q _ _).mp b
  exact x.decreases j y (nat_trans _ hk _ s)

theorem rest_small (v : JointSeries C g F R) (j : MapOn G (power ωₘ) (power ωₘ))
    (t : ∀ x y, edge G x y → ReadBlocks R x y) (l : Bor X)
    {Q p W ρ : M} (h : RepresentativeLaw Q p W ρ)
    (a : BinaryChart c f) (o : openCantor U)
    (cover : ∀ x y z, x ∈ₘ X → edge G x y → edge f y z → z ∈ₘ U)
    {r : Price M} (hr : 0 < r) (hr' : r < 1) :
    ∃ i Y y, i ∈ₘ ωₘ ∧ Rest G f U X i Y ∧ edge ρ Y y ∧ ¬ code r ∈ₘ y := by
  obtain ⟨H,m,q,b⟩ := rest_sequence v j t l f U
  have van : IU845.Vanishes H := by
    intro x
    by_cases k : x ∈ₘ X
    · obtain ⟨y,e⟩ := j.2.1 _ (l.1 _ k)
      obtain ⟨z,w⟩ := a.bij.1.2.1 _ (j.val e).2
      obtain ⟨i,u,p'⟩ := core_covers a o w (cover _ _ _ k e w)
      obtain ⟨Y,g'⟩ := m.get u
      obtain ⟨A,B,r',s,d⟩ := b _ _ g'
      exact ⟨i,Y,g',fun v' => ((d x).mp v').2 ((back_read j s e).mpr (p' _ r'))⟩
    obtain ⟨Y,g'⟩ := m.get zero_nat
    obtain ⟨_,_,_,_,d⟩ := b _ _ g'
    exact ⟨_,Y,g',fun v' => k ((d x).mp v').1⟩
  obtain ⟨i,Y,y,g',z,w⟩ := h.law.2.2.2 H m q van (code r) (price_frac hr')
    (price_positive hr hr').2
  exact ⟨i,Y,y,(m.pair g').1,b _ _ g',z,w⟩

