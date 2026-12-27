import IU885Receiver

/-! The constants of unary random slices are unique. Recover their
entire graph in M using a single fixed finite test budget, while retaining
the full null certificate at every internal precision. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {D Q F b z q r S T : M}

def Slice (F b q : M) := FairAE ωₘ (fun z => AtJoin F b z q)
def UniformSlices (F H : M) :=
  Graph H (power ωₘ) Target ∧ ∀ b q, edge H b q ↔ Tape b ∧ Slice F b q

theorem atJoin_class (c : Classes Q) (g : MapOn F D Q) (h : AtJoin F b z q) :
    Target q := by
  obtain ⟨_,_,_,_,e⟩ := h
  exact (c q).mp (g.val e).2

theorem fair_mono {P R : M → Prop} (h : FairAE ωₘ P)
    (k : ∀ x, Tape x → P x → R x) : FairAE ωₘ R := by
  intro n hn
  obtain ⟨U,o,v,w⟩ := h n hn
  exact ⟨U,o,fun x hx r => v x hx (mt (k x hx) r),w⟩

theorem heavy_of_fair {P : M → Prop} (s : Bank S (num 4)) (h : FairAE ωₘ P) :
    Heavy S P := (thin_iff s _).mpr (h _ (num_nat _))

theorem overlap {P R : M → Prop} (s : Bank S (num 4)) (h : Heavy S P) (l : Heavy S R) :
    ∃ z, Tape z ∧ P z ∧ R z := by
  obtain ⟨U,u,k⟩ := h
  obtain ⟨V,v,p⟩ := l
  obtain ⟨z,t,a,d,_⟩ := no_cheap_cover s U V U u v u
  exact ⟨z,t,Classical.byContradiction (fun f => a (k z t f)),
    Classical.byContradiction (fun f => d (p z t f))⟩

theorem slice_unique (g : MapOn F D Q) (h : Slice F b q) (k : Slice F b r) : q = r := by
  obtain ⟨S,s⟩ := bank_exists (M:=M) (num 4)
  obtain ⟨_,_,u,v⟩ := overlap s (heavy_of_fair s h) (heavy_of_fair s k)
  exact atJoin_unique g u v

def Chart (F T : M) :=
  ∀ b z q, Tape b → Tape z → (edge T (op b z) q ↔ AtJoin F b z q)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8000 in
theorem chart (s : Degrees D) (g : MapOn F D Q) :
    ∃ T, MapOn T (prod (power ωₘ) (power ωₘ)) Q ∧ Chart F T := by
  let R := fun p q => ∃ b z, IsOP b z p ∧ AtJoin F b z q
  have ht (p : M) (k : p ∈ₘ prod (power ωₘ) (power ωₘ)) : ∃ q, q ∈ₘ Q ∧ R p q := by
    obtain ⟨b,z,_,_,rfl⟩ := prod_elim k
    obtain ⟨q,v,w⟩ := atJoin_total s g b z
    exact ⟨q,v,b,z,op_spec.mpr rfl,w⟩
  have hu (p : M) (_ : p ∈ₘ prod (power ωₘ) (power ωₘ)) (q r : M)
      (u : R p q) (v : R p r) : q = r := by
    obtain ⟨b,z,m,h⟩ := u
    obtain ⟨a,x,n,k⟩ := v
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp m).symm.trans (op_spec.mp n))
    exact atJoin_unique g h k
  obtain ⟨T,h,e⟩ := graph_of R (by iu884_formula) ht hu
  refine ⟨T,h,fun b z q hb hz => (e _ _).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,a,x,t,k⟩
    obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp t)
    exact k
  · exact fun k => ⟨op_mem.mpr ⟨power_spec.mpr hb,power_spec.mpr hz⟩,b,z,op_spec.mpr rfl,k⟩

def ChartCut (S T b q : M) :=
  Heavy S (fun z => ∃ p, IsOP b z p ∧ edge T p q)

theorem chartCut_iff (t : Chart F T) (hb : Tape b) :
    ChartCut S T b q ↔ Heavy S (fun z => AtJoin F b z q) := by
  have e (z : M) (hz : Tape z) : (∃ p, IsOP b z p ∧ edge T p q) ↔ AtJoin F b z q := by
    rw [← t b z q hb hz]
    exact ⟨by rintro ⟨p,k,w⟩; rwa [op_spec.mp k] at w,
      fun k => ⟨_,op_spec.mpr rfl,k⟩⟩
  exact ⟨fun h => Thin.mono h (fun z hz => mt (e z hz).mp),
    fun h => Thin.mono h (fun z hz => mt (e z hz).mpr)⟩

theorem canonical (s : Degrees D) (c : Classes Q) (g : MapOn F D Q)
    (h : ∀ b, Tape b → ∃ q, Target q ∧ Slice F b q) :
    ∃ H, UniformSlices F H := by
  obtain ⟨S,m⟩ := bank_exists (M:=M) (num 4)
  obtain ⟨T,_,t⟩ := chart s g
  have cut (b q : M) (hb : Tape b) : ChartCut S T b q ↔ Slice F b q := by
    rw [chartCut_iff t hb]
    refine ⟨?_,fun k => heavy_of_fair m k⟩
    intro k
    obtain ⟨r,_,v⟩ := h _ hb
    obtain ⟨_,_,u,w⟩ := overlap m k (heavy_of_fair m v)
    exact (atJoin_unique g u w).symm ▸ v
  have ht (b : M) (u : b ∈ₘ power ωₘ) : ∃ q, q ∈ₘ Q ∧ ChartCut S T b q := by
    obtain ⟨q,w,v⟩ := h _ (power_spec.mp u)
    exact ⟨q,(c q).mpr w,(cut _ _ (power_spec.mp u)).mpr v⟩
  have hu (b : M) (u : b ∈ₘ power ωₘ) (q r : M) (v : ChartCut S T b q)
      (w : ChartCut S T b r) : q = r :=
    slice_unique g ((cut _ _ (power_spec.mp u)).mp v) ((cut _ _ (power_spec.mp u)).mp w)
  obtain ⟨H,hH,k⟩ := graph_of (ChartCut S T) (by iu884_formula) ht hu
  refine ⟨H,⟨?_,hH.2⟩,fun b q => (k _ _).trans ?_⟩
  · intro p hp
    obtain ⟨i,v,a,d,e⟩ := hH.1 p hp
    exact ⟨i,v,a,(c _).mp d,e⟩
  · exact ⟨fun a => ⟨power_spec.mp a.1,(cut _ _ (power_spec.mp a.1)).mp a.2⟩,
      fun a => ⟨power_spec.mpr a.1,(cut _ _ a.1).mpr a.2⟩⟩

end InvariantsUniversality.Internal884.Q885
