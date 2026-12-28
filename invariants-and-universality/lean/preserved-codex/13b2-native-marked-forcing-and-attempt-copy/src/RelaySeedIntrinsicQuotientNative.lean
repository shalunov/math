import RelayInternalRelQuotientNative
import RelaySeedQuotientNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

structure SeedFilter (V : ZFCModel.{0}) (D F : V.obj) : Prop where
  whole : V.mem D F
  proper : ¬ V.mem V.empty F
  up : ∀ B C, V.mem B F → V.sub B C → V.sub C D → V.mem C F
  meet : ∀ B C A, V.mem B F → V.mem C F →
    (∀ x, V.mem x A ↔ V.mem x B ∧ V.mem x C) → V.mem A F

private theorem seedTestSet {D A f g : V.obj} (ff : V.Map f D A) (gg : V.Map g D A)
    (b : Bool) : ∃ C, ∀ x, V.mem x C ↔ V.mem x D ∧ testAt V b (V.app f x) (V.app g x) := by
  have form : V.D (fun s =>
      ∃ u v, V.atPair (s 1) (s 0) u ∧ V.atPair (s 2) (s 0) v ∧ testAt V b u v) := by
    cases b <;> unfold testAt <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> sets16410
  obtain ⟨C,c⟩ := V.cut D (push f (V.env g))
    (fun s => ∃ u v, V.atPair (s 1) (s 0) u ∧ V.atPair (s 2) (s 0) v ∧ testAt V b u v) form
  change ∀ x, V.mem x C ↔ V.mem x D ∧
    ∃ u v, V.atPair f x u ∧ V.atPair g x v ∧ testAt V b u v at c
  exact ⟨C,fun x => (c x).trans (and_congr_right fun xD =>
    ⟨fun ⟨_,_,a,t,j⟩ => (map_at ff a).symm ▸ ((map_at gg t).symm ▸ j),
      fun j => ⟨_,_,(ff.2 _ xD).2,(gg.2 _ xD).2,j⟩⟩)⟩

private theorem seedTestGraph {D F H A : V.obj} (stock : ∀ f, V.mem f H → V.Map f D A)
    (b : Bool) : ∃ R, V.Rel H H R (fun f g => modSeed V D F f g b) := by
  obtain ⟨R,r⟩ := V.relate H H (push D (V.env F)) (fun s =>
    ∃ C, V.mem C (s 3) ∧ ∀ x, V.mem x C ↔ V.mem x (s 2) ∧
      ∃ u v, V.atPair (s 0) x u ∧ V.atPair (s 1) x v ∧ testAt V b u v)
    (by cases b <;> unfold testAt <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> sets16410)
  change V.Rel H H R (fun f g => ∃ C, V.mem C F ∧ ∀ x, V.mem x C ↔ V.mem x D ∧
    ∃ u v, V.atPair f x u ∧ V.atPair g x v ∧ testAt V b u v) at r
  refine ⟨R,r.1,?_⟩
  intro f g fh gh
  have ff := stock f fh
  have gg := stock g gh
  have trans x : (V.mem x D ∧ ∃ u v, V.atPair f x u ∧ V.atPair g x v ∧ testAt V b u v) ↔
      V.mem x D ∧ testAt V b (V.app f x) (V.app g x) :=
    and_congr_right fun xx => ⟨fun ⟨_,_,a,d,t⟩ => (map_at ff a).symm ▸ ((map_at gg d).symm ▸ t),
      fun t => ⟨_,_,(ff.2 _ xx).2,(gg.2 _ xx).2,t⟩⟩
  exact (r.2 _ _ fh gh).trans
    ⟨fun ⟨C,cc,c⟩ => ⟨C,cc,fun x => (c x).trans (trans x)⟩,
      fun ⟨C,cc,c⟩ => ⟨C,cc,fun x => (c x).trans (trans x).symm⟩⟩

private theorem modSeed_refl {D F f : V.obj} (uf : SeedFilter V D F) :
    modSeed V D F f f true := ⟨D,uf.whole,fun _ => ⟨fun a => ⟨a,rfl⟩,And.left⟩⟩

private theorem modSeed_symm {D F f g : V.obj} (h : modSeed V D F f g true) :
    modSeed V D F g f true := by
  obtain ⟨C,c,r⟩ := h
  exact ⟨C,c,fun x => (r _).trans (and_congr_right fun _ => eq_comm)⟩

private theorem modSeed_imp₂ {D F A f g h k u v : V.obj} {b c e : Bool}
    (uf : SeedFilter V D F) (um : V.Map u D A) (vm : V.Map v D A)
    (a : modSeed V D F f g b) (d : modSeed V D F h k c)
    (logic : ∀ x, V.mem x D → testAt V b (V.app f x) (V.app g x) →
      testAt V c (V.app h x) (V.app k x) → testAt V e (V.app u x) (V.app v x)) :
    modSeed V D F u v e := by
  obtain ⟨N,n,nr⟩ := a
  obtain ⟨P,p,pr⟩ := d
  obtain ⟨I,ir⟩ := V.cut N (V.env P) (fun s => V.mem (s 0) (s 1)) (by sets16410)
  change ∀ x, V.mem x I ↔ V.mem x N ∧ V.mem x P at ir
  obtain ⟨C,cr⟩ := seedTestSet um vm e
  have up : V.sub I C := by
    intro x ix
    obtain ⟨nx,px⟩ := (ir _).mp ix
    have n0 := (nr _).mp nx
    have p0 := (pr _).mp px
    exact (cr _).mpr ⟨n0.1,logic _ n0.1 n0.2 p0.2⟩
  exact ⟨C,uf.up _ _ (uf.meet _ _ _ n p ir) up (fun x hx => ((cr _).mp hx).1),cr⟩

/-- Genuinely construct the bounded mod-filter ultrapower in the
interpreted model without having a target embedding or evaluation
map in advance. Both equality and inherited membership are exact. -/
theorem intrinsic_bounded_seed_quotient {D F H A : V.obj}
    (uf : SeedFilter V D F) (stock : ∀ f, V.mem f H → V.Map f D A) :
    ∃ U q μ, V.Map q H U ∧ V.Onto q H U ∧
      (∀ f g, V.mem f H → V.mem g H → (V.app q f = V.app q g ↔ modSeed V D F f g true)) ∧
      (∀ f g, V.mem f H → V.mem g H →
        (V.atPair μ (V.app q f) (V.app q g) ↔ modSeed V D F f g false)) := by
  obtain ⟨E,er⟩ := seedTestGraph stock true
  obtain ⟨N,nr⟩ := seedTestGraph stock false
  have eqv : InternalEquiv V H E := by
    refine ⟨fun x hx => (er.2 _ _ hx hx).mpr (modSeed_refl uf),?_,?_⟩
    · intro x y hx hy m
      exact (er.2 _ _ hy hx).mpr (modSeed_symm ((er.2 _ _ hx hy).mp m))
    · intro x y z hx hy hz a b
      exact (er.2 _ _ hx hz).mpr
        (modSeed_imp₂ uf (stock _ hx) (stock _ hz) ((er.2 _ _ hx hy).mp a)
          ((er.2 _ _ hy hz).mp b) (fun _ _ a b => Eq.trans a b))
  have mono {x y z w : V.obj} (_hx : V.mem x H) (hy : V.mem y H)
      (hz : V.mem z H) (hw : V.mem w H) (a : modSeed V D F x z true) (b : modSeed V D F y w true)
      (m : modSeed V D F x y false) : modSeed V D F z w false := by
    have l : modSeed V D F z y false :=
      modSeed_imp₂ uf (stock _ hz) (stock _ hy) a m (fun _ _ e t => e ▸ t)
    exact modSeed_imp₂ uf (stock _ hz) (stock _ hw) b l (fun _ _ e t => e ▸ t)
  obtain ⟨U,q,μ,qm,onto,eq,mem⟩ := relation_descends_to_internal_quotient (L := N) eqv (by
    intro x x' y y' hx hx' hy hy' a b
    rw [nr.2 _ _ hx hy,nr.2 _ _ hx' hy']
    have l := (er.2 _ _ hx hx').mp a
    have r := (er.2 _ _ hy hy').mp b
    exact ⟨mono hx hy hx' hy' l r,
      mono hx' hy' hx hy (modSeed_symm l) (modSeed_symm r)⟩)
  exact ⟨U,q,μ,qm,onto,fun _ _ hx hy => (eq _ _ hx hy).trans (er.2 _ _ hx hy),
    fun _ _ hx hy => (mem _ _ hx hy).trans (nr.2 _ _ hx hy)⟩

end IU13B2.Dyadic.InternalTree.Loom
