import ClassMetric1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}} {α : Type (u+2)} [NormedAddCommGroup α]
open Filter Topology

variable (p : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α))
variable {C₀ : S.{u}} (q : Seqs p C₀)
variable (L : Classes p q X)

theorem model (c : Frame V m) (hq : OrderCode V N Q) :
    ∃ P₀ E₀ A₀ I₀ Y D₀, ∃ d : Evaluation V N X P₀ E₀ A₀ I₀ Y D₀ (normAddGroupNorm α),
      d.val = L.val := by
  obtain ⟨f,_,fn,read⟩ := constants p q L c
  obtain ⟨E₀,he,w⟩ := (fn.2 _ p.unit).1
  have zero := (read _ _ w).trans p.zero
  obtain ⟨P₀,hp,sq⟩ := c.prod L.inside L.inside
  obtain ⟨A₀,ha,add,l⟩ := addition p q L c hp sq
  obtain ⟨I₀,hi,inv,g⟩ := inversion p q L c sq ha add l he zero
  obtain ⟨Y,hy,D₀,hd,dist₀,s⟩ := classDistance p q L c hq hp sq
  refine ⟨P₀,E₀,A₀,I₀,Y,D₀,⟨p.omega,L.inside,hp,sq,he,ha,add,hi,inv,hy,hd,dist₀,L.val,
    fun _ x _ y => faithful p q L x y,zero,l,g,?_⟩,rfl⟩
  intro a b t u
  have r := s _ _ _ u
  rw [dist_eq_norm] at r
  exact r

theorem dense (ha : a ∈ X) {ε : ℝ} (h : 0 < ε) :
    ∃ x ∈ U, dist (L.val a) (p.val x) < ε := by
  obtain ⟨f,hf⟩ := L.repr _ ha
  obtain ⟨u,v⟩ := (L.mem _ ha _).mp hf
  obtain ⟨n,b⟩ := Metric.tendsto_atTop.mp (q.tends _ u) ε h
  exact ⟨_,(atEdge N (q.fn _ u) n).1,by rw [v,dist_comm]; exact b n le_rfl⟩

end IU1795.Ordinary.Cauchy
end
