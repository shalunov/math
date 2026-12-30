import IU13BMountShort
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

/-- Every internally countable subset of the closed stage belongs to it.
No external countability of the ambient membership structure is used. -/
theorem Stocked.collect_omega (p : Stocked M P) (s : M.sub A P)
    (m : M.Map e M.omega A) (o : M.Onto e M.omega A) : M.mem A P := by
  have ep := all_lists_below p.lists s _ m
  obtain ⟨B,bp,eb,t⟩ := p.bounds _ ep
  have pred : Adm M (fun X s => ∃ i, M.mem i X ∧ graphIn M X (s 2) i (s 4)) :=
    (graphIn_adm M 2 0 4 (by decide) (by decide) (by decide)).some 0
  obtain ⟨D,dp,r⟩ := p.toLocal.sep bp ep (fun X z y => ∃ i, M.mem i X ∧ graphIn M X z i y) pred
  suffices h : D = A from h ▸ dp
  apply M.laws.ext
  intro y
  rw [r]
  constructor
  · rintro ⟨yb,i,ip,g⟩
    exact (pair_domain m ((graphIn_iff p.trans ep ip (p.trans _ bp _ yb)).mp g)).2
  intro ya
  obtain ⟨i,iw,rfl⟩ := o _ ya
  have z := (m.2 _ iw).2
  have ip := p.trans _ p.nat _ iw
  exact ⟨edge_mem t eb z,_,ip,(graphIn_iff p.trans ep ip (s _ ya)).mpr z⟩

theorem Stocked.all_graphs (p : Stocked M P) (a : M.sub A P) (b : M.sub B P)
    (h : M.Map e M.omega A) (o : M.Onto e M.omega A) (m : M.Map F A B) :
    M.mem F P := by
  obtain ⟨R,r⟩ := M.relate M.omega F (push F (M.env e))
    (fun u => ∃ x y, M.atPair (u 3) (u 0) x ∧ M.atPair (u 2) x y ∧ u 1 = M.ordered x y)
    (by sets16410)
  change M.Rel M.omega F R (fun i z => ∃ x y, M.atPair e i x ∧ M.atPair F x y ∧ z = M.ordered x y) at r
  obtain ⟨f,g,k⟩ := select r (by
    intro i iw
    have l := h.2 i iw
    have d := (m.2 _ l.1).2
    exact ⟨_,d,_,_,l.2,d,rfl⟩)
  refine p.collect_omega ?_ g ?_
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := m.1 _ hz
    exact p.ordered (a _ hx) (b _ (m.2 _ hx).1)
  intro z zs
  obtain ⟨x,xa,rfl⟩ := m.1 _ zs
  obtain ⟨i,iw,rfl⟩ := o _ xa
  obtain ⟨y,t,u,v,q⟩ := k _ iw
  rw [←map_at h u] at v q
  exact ⟨i,iw,by rw [q,map_at m v]⟩
end IU13B1.Neeman
