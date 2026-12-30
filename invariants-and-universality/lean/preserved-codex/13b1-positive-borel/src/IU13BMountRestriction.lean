import IU13BMountRealize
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

variable {N R : M.obj}

theorem Carrier.bounded (c : Carrier M Z κ ρ E F T R N G)
    (l : Local M Z) (k : M.mem κ Z) (b : M.mem L Z) (tr : M.isTrans L)
    (rct : Rectangles M Z κ E F) (chart : LowTerms M Z κ L ρ E V)
    (bound : ∀ p, M.mem p V → M.mem (M.app G p) J)
    (m : M.Rel V V μ (fun p q => ShortExtenderRead M F p q false)) :
    BoundedRead M V μ G J := by
  have sub := low_sub c.terms chart (l.trans _ b)
  have same p q (u : M.mem p V) (v : M.mem q V) :=
    (m.2 p q u v).trans (c.reads.2 p q (sub _ u) (sub _ v)).symm
  have dom p q (e : M.atPair μ q p) : M.mem q V := by
    obtain ⟨_,_,a,_,h⟩ := m.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) h
    exact a
  refine ⟨?_,dom,fun p u => ⟨(c.map.2 _ (sub _ u)).2,bound p u⟩,
    fun _ _ a => map_at c.map a,?_⟩
  · intro U u w
    obtain ⟨p,a,h⟩ := c.founded U (fun _ z => sub _ (u _ z)) w
    exact ⟨p,a,fun q v t => h q v ((same _ _ (u _ v) (u _ a)).mp t)⟩
  intro p pv y
  rw [c.incoming (sub _ pv)]
  constructor
  · rintro ⟨q,qt,qp,rfl⟩
    obtain ⟨d,v,s,e⟩ := trim_representative c.terms chart rct l k b tr c.reads pv qt qp
    exact ⟨d,(same _ _ v pv).mpr s,(c.same_value qt (sub _ v) e).symm⟩
  rintro ⟨q,qp,e⟩
  have v := dom p q qp
  exact ⟨q,sub _ v,(same _ _ v pv).mp qp,e⟩

theorem BoundedRead.record (h : BoundedRead M V μ G J)
    (m : M.Rel V V μ (fun p q => ShortExtenderRead M F p q false))
    (t : TwoStocks M Y κ ρ E F)
    (reflects : ∀ p q, M.mem p V → M.mem q V → M.mem (M.app G p) (M.app G q) → ShortExtenderRead M F p q false)
    (u : M.Map I V B) (v : ∀ p, M.mem p V → M.app G p = M.app I p) :
    BinaryRecord M F I := by
  obtain ⟨_,_,f,_,_⟩ := t.binary
  intro i j S a b x y C test p q e
  have px := (pair_domain u p).1
  have qy := (pair_domain u q).1
  have ax := v _ px
  have by' := v _ qy
  rw [map_at u p] at ax
  rw [map_at u q] at by'
  rw [←ax,←by',h.law _ qy]
  have s := (m.2 _ _ px qy).trans (RankSets.short_extender_read_unique_test f (pair_domain f e).1 test)
  rw [map_at f e] at s
  constructor
  · exact fun a => ⟨_,s.mpr a,rfl⟩
  rintro ⟨z,zq,eq⟩
  exact s.mp ((m.2 _ _ px qy).mpr (reflects _ _ px qy ((h.law _ qy _).mpr ⟨z,zq,eq⟩)))
end IU13B1.Neeman
