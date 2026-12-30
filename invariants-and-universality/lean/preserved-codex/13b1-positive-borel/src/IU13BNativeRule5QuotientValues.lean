import IU13BNativeRule5QuotientStock

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- An evaluation of the representative p at its seed, read by graph
membership only. No default application at an undefined argument is used. -/
def QuotientRead (V : ZFCModel.{0}) (j p y : V.obj) : Prop :=
  ∃ f a t, p = V.ordered f a ∧ V.atPair j f t ∧ V.atPair t a y

theorem quotient_read_unique {δ H X Y j Ambient E τ α A p : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H) (td : V.mem τ δ)
    (ar : V.mem A (V.app H δ))
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X)
    (seed : ∀ D a, V.sub D τ → V.mem a α →
      (Scope.SeedMember V Ambient V.empty V.one E D a ↔ V.mem a (V.app j D)))
    (rep : Scope.Representative V Ambient V.empty V.one τ A α E p) :
    ∃ y, V.mem y (V.app j A) ∧ QuotientRead V j p y ∧
      ∀ u, QuotientRead V j p u → u = y := by
  obtain ⟨f,_,a,aa,D,_,ds,fm,hit,rfl⟩ := rep
  have dr := rank_subset_mem h (h.ordinals d.1.1 (at_top _ _) _ td) ds
  have fx := inc _ (rank_map_mem d h dr ar fm)
  have jf := quotient_map_image e tx ty fx (inc _ dr) (inc _ ar) fm
  have val := jf.2 _ ((seed _ _ ds aa).mp hit)
  refine ⟨_,val.1,⟨f,a,_,rfl,(e.1.2 _ fx).2,val.2⟩,?_⟩
  rintro u ⟨g,b,t,eq,jg,read⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  rw [← map_at e.1 jg] at read
  exact (map_at jf read).symm

/-- Z is the literal range of the evaluation in j(A), before any
transitive collapse. The same function explains every constant. -/
structure QuotientValues (V : ZFCModel.{0}) (Ambient τ α A E j P Z c : V.obj) : Prop where
  stock : ∀ p, V.mem p P ↔ Scope.Representative V Ambient V.empty V.one τ A α E p
  map : V.Map c P Z
  onto : V.Onto c P Z
  range : V.sub Z (V.app j A)
  graph : ∀ p, V.mem p P → ∀ y, V.atPair c p y ↔ QuotientRead V j p y
  value : ∀ f a, V.mem (V.ordered f a) P → V.app c (V.ordered f a) = V.app (V.app j f) a
  constant : ∀ x, V.mem x A → ∃ f, V.Map f τ A ∧ (∀ b, V.mem b τ → V.atPair f b x) ∧
    V.mem (V.ordered f V.empty) P ∧ V.atPair c (V.ordered f V.empty) (V.app j x)
  constants : ∀ x, V.mem x A → ∀ y, Scope.ConstantValue V Ambient τ P c x y ↔ y = V.app j x

/-- The exact representative stock and evaluation are internal objects.
Only P needs a rank bound here. In particular the elementary target need
not itself lie below δ. -/
theorem quotient_values {δ H X Y j Ambient E τ α A : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H) (incl : V.sub (V.app H δ) Ambient)
    (td : V.mem τ δ) (ad : V.mem α δ) (ha : Inaccessible V α)
    (ar : V.mem A (V.app H δ))
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) (sub : V.sub α (V.app j τ))
    (seed : ∀ D a, V.sub D τ → V.mem a α →
      (Scope.SeedMember V Ambient V.empty V.one E D a ↔ V.mem a (V.app j D))) :
    ∃ P Z c, V.mem P (V.app H δ) ∧ QuotientValues V Ambient τ α A E j P Z c := by
  obtain ⟨P,pr,stock⟩ := quotient_stock Ambient E d h td ad ar
  have unique (p) (pp : V.mem p P) :=
    quotient_read_unique d h td ar e tx ty inc seed ((stock p).mp pp)
  obtain ⟨c,r⟩ := V.relate P (V.app j A) (V.env j)
    (fun q => QuotientRead V (q 2) (q 0) (q 1)) (by unfold QuotientRead; sets16410)
  change V.Rel P (V.app j A) c (QuotientRead V j) at r
  obtain ⟨cm,rows⟩ := r.map (by
    intro p pp
    obtain ⟨y,ya,read,u⟩ := unique p pp
    exact ⟨y,ya,read,fun b _ => u b⟩)
  have graph (p) (pp : V.mem p P) (y) : V.atPair c p y ↔ QuotientRead V j p y := by
    obtain ⟨v,va,read,u⟩ := unique p pp
    constructor
    · intro py
      rw [← map_at cm py]
      exact rows p pp
    · intro py
      rw [u y py]
      exact (r.2 _ _ pp va).mpr read
  obtain ⟨Z,z⟩ := V.cut (V.app j A) (push P (V.env c))
    (fun q => ∃ p, V.mem p (q 1) ∧ V.atPair (q 2) p (q 0)) (by sets16410)
  change ∀ y, V.mem y Z ↔ V.mem y (V.app j A) ∧ ∃ p, V.mem p P ∧ V.atPair c p y at z
  have cz : V.Map c P Z :=
    ⟨cm.1,fun p pp => ⟨(z _).mpr ⟨(cm.2 _ pp).1,p,pp,(cm.2 _ pp).2⟩,(cm.2 _ pp).2⟩⟩
  have onto : V.Onto c P Z := by
    intro y yz
    obtain ⟨p,pp,py⟩ := ((z _).mp yz).2
    exact ⟨p,pp,map_at cm py⟩
  have kr := h.ordinals d.1.1 (at_top _ _) _ td
  have za := ha.1.1.1 _ ha.2.1 _ V.laws.infinity.1.1
  have zu := incl _ (h.ordinals d.1.1 (at_top _ _) _ (d.1.1.1 _ ad _ za))
  have constant (x) (xa : V.mem x A) : ∃ f, V.Map f τ A ∧ (∀ b, V.mem b τ → V.atPair f b x) ∧
      V.mem (V.ordered f V.empty) P ∧ V.atPair c (V.ordered f V.empty) (V.app j x) := by
    obtain ⟨f,r⟩ := V.relate τ A (V.env x) (fun q => q 1 = q 2) (by sets16410)
    change V.Rel τ A f (fun _ y => y = x) at r
    have fm := (r.map (fun _ _ => ⟨x,xa,rfl,fun _ _ eq => eq⟩)).1
    have fr := rank_map_mem d h kr ar fm
    have const (b) (bk : V.mem b τ) := (r.2 b x bk xa).mpr rfl
    have ds : V.sub τ τ := fun _ u => u
    have pp := (stock (V.ordered f V.empty)).mpr
      ⟨_,incl _ fr,_,za,_,incl _ kr,ds,fm,(seed _ _ ds za).mpr (sub _ za),rfl⟩
    have xx := tx _ (inc _ ar) _ xa
    exact ⟨f,fm,const,pp,(graph _ pp _).mpr ⟨f,_,_,rfl,(e.1.2 _ (inc _ fr)).2,
      quotient_constant_image e tx ty (inc _ fr) (inc _ kr) xx const _ (sub _ za)⟩⟩
  refine ⟨P,Z,c,pr,stock,cz,onto,fun _ yz => ((z _).mp yz).1,graph,?_,constant,?_⟩
  · intro f a pp
    obtain ⟨g,_,b,ba,D,_,ds,gm,hit,eq⟩ := (stock _).mp pp
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    have dr := rank_subset_mem h kr ds
    have fx := inc _ (rank_map_mem d h dr ar gm)
    have jf := quotient_map_image e tx ty fx (inc _ dr) (inc _ ar) gm
    exact map_at cm ((graph _ pp _).mpr
      ⟨_,_,_,rfl,(e.1.2 _ fx).2,(jf.2 _ ((seed _ _ ds ba).mp hit)).2⟩)
  · intro x xa y
    constructor
    · rintro ⟨f,_,a,_,p,pp,rfl,const,py⟩
      obtain ⟨g,_,b,ba,D,_,ds,gm,_,eq⟩ := (stock _).mp pp
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      have dr := rank_subset_mem h kr ds
      have fx := inc _ (rank_map_mem d h dr ar gm)
      have jx := quotient_constant_image e tx ty fx (inc _ kr) (tx _ (inc _ ar) _ xa) const _ (sub _ ba)
      exact (map_at cm py).symm.trans (map_at cm ((graph _ pp _).mpr
        ⟨_,_,_,rfl,(e.1.2 _ fx).2,jx⟩))
    · rintro rfl
      obtain ⟨f,fm,const,pp,py⟩ := constant _ xa
      exact ⟨_,incl _ (rank_map_mem d h kr ar fm),_,zu,_,pp,rfl,const,py⟩

end IU13B1.RankClock.Rule5
