import NeemanComparison
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {X P j t θ H Q κ Λ E F T R L D f a : M.obj}

/-- The exact Separation instance for trimming a representative to a
bounded value stock. Relativization uses only the actual graph. -/
def Domains (M : ZFCModel.{0}) (X : M.obj) :=
  ∀ k, M.mem k X → ∀ l, M.mem l X → ∀ g, M.mem g X →
    ∃ d, M.mem d X ∧ ∀ i, M.mem i d ↔ M.mem i k ∧ ∃ x, M.mem x l ∧ M.atPair g i x

private def DomainIn (M : ZFCModel.{0}) (X : M.obj) :=
  ∀ k, M.mem k X → ∀ l, M.mem l X → ∀ g, M.mem g X →
    ∃ d, M.mem d X ∧ ∀ i, M.mem i X → (M.mem i d ↔ M.mem i k ∧
      ∃ x, M.mem x X ∧ M.mem x l ∧ graphIn M X g i x)

private theorem domains_iff (tx : M.isTrans X) : Domains M X ↔ DomainIn M X := by
  unfold Domains DomainIn
  refine forall_congr' fun k => imp_congr_right fun kx => forall_congr' fun l =>
    imp_congr_right fun lx => forall_congr' fun g => imp_congr_right fun gx =>
      exists_congr fun d => and_congr_right fun dx => ?_
  constructor
  · intro h i ix
    rw [h]
    refine and_congr_right fun _ => ?_
    exact ⟨fun ⟨x,m,p⟩ => ⟨x,tx _ lx _ m,m,(graphIn_iff tx gx ix (tx _ lx _ m)).mpr p⟩,
      fun ⟨x,a,m,p⟩ => ⟨x,m,(graphIn_iff tx gx ix a).mp p⟩⟩
  intro h i
  constructor
  · intro m
    have ix := tx _ dx _ m
    obtain ⟨e,x,a,l',p⟩ := (h i ix).mp m
    exact ⟨e,x,l',(graphIn_iff tx gx ix a).mp p⟩
  rintro ⟨e,x,l',p⟩
  have ix := tx _ kx _ e
  have ax := tx _ lx _ l'
  exact (h i ix).mpr ⟨e,x,ax,l',(graphIn_iff tx gx ix ax).mpr p⟩

theorem domains_transfer (e : Elementary M X P j) (tx : M.isTrans X)
    (tp : M.isTrans P) (d : M.mem t X) : Domains M X ↔ Domains M P := by
  rw [domains_iff tx,domains_iff tp]
  have read := ((member M 5 1).and (graphIn_adm M 2 4 5 (by decide) (by decide) (by decide))).some 5
  have test := ((member M 4 3).iff ((member M 4 0).and read)).all 4
  exact e.transfer3 ((((test.some 3).all 2).all 1).all 0) d d d

theorem rank_domains (h : levels M θ H) : Domains M (M.app H θ) := by
  intro k kx l _ g _
  obtain ⟨d,r⟩ := M.cut k (push l (M.env g))
    (fun v => ∃ x, M.mem x (v 1) ∧ M.atPair (v 2) (v 0) x) (by sets16410)
  change ∀ i, M.mem i d ↔ M.mem i k ∧ ∃ x, M.mem x l ∧ M.atPair g i x at r
  obtain ⟨i,v,s⟩ := (h.2 _ (at_top _ _) _).mp kx
  exact ⟨d,(h.2 _ (at_top _ _) _).mpr ⟨i,v,fun _ z => s _ ((r _).mp z).1⟩,r⟩

structure Local (M : ZFCModel.{0}) (X : M.obj) : Prop extends Fragment M X where
  domains : Domains M X

theorem rank_local (o : M.Ordinal θ) (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H) (w : M.mem M.omega (M.app H θ)) : Local M (M.app H θ) :=
  ⟨rank_fragment o lim h w,rank_domains h⟩

theorem Local.up (h : Local M X) (e : Elementary M X P j) (tp : M.isTrans P) :
    Local M P :=
  ⟨h.toFragment.up e tp,(domains_transfer e h.trans tp h.nat).mp h.domains⟩

theorem Local.down (h : Local M X) (e : Elementary M P X j) (tp : M.isTrans P)
    (wp : M.mem M.omega P) : Local M P :=
  ⟨h.toFragment.down e tp wp,(domains_transfer e tp h.trans wp).mpr h.domains⟩

theorem Local.trim (h : Local M Q) (k : M.mem κ Q) (l : M.mem L Q) (u : M.mem f Q)
    (m : PartialFunctionOn M κ Q f D) :
    ∃ d g, M.mem d Q ∧ M.mem g Q ∧ PartialFunctionOn M κ L g d ∧
      M.sub g f ∧ ∀ i x, M.atPair g i x ↔ M.atPair f i x ∧ M.mem x L := by
  obtain ⟨d,dx,r⟩ := h.domains _ k _ l _ u
  have mf := m.2.map
  have dd : M.sub d D := by
    intro i id'
    obtain ⟨_,_,_,q⟩ := (r i).mp id'
    exact (pair_domain mf q).1
  obtain ⟨g,gx,mg,s,t⟩ := h.restrict dx l u mf dd (by
    intro i id'
    obtain ⟨_,_,xl,q⟩ := (r i).mp id'
    rwa [map_at mf q])
  refine ⟨d,g,dx,gx,⟨fun _ a => ((r _).mp a).1,LevyGraph.of_map mg⟩,s,fun i x => ?_⟩
  constructor
  · exact fun a => ⟨s _ a,(pair_domain mg a).2⟩
  rintro ⟨p,xl⟩
  have id' := (r i).mpr ⟨m.1 _ (pair_domain mf p).1,x,xl,p⟩
  exact ((t i id').trans (map_at mf p)) ▸ (mg.2 _ id').2

end IU13B1.Neeman
