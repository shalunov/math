import IU13BMountNativeNatural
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
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

namespace Plane
variable (p₀ : Plane M Q κ Λ E F H T R P G)
include p₀

theorem extend_input (u : Entry M Q κ Λ E f a) :
    ∃ g, M.mem g Q ∧ M.Map g κ Q ∧ ev M G g a = ev M G f a := by
  obtain ⟨fq,al,D,A,m,_,_⟩ := id u
  obtain ⟨B,bq,fb,t⟩ := p₀.bounds _ fq
  have pred : AdmittedTest M (fun X f i y => ∀ z, M.mem z X → graphIn M X f i z → y = z) :=
    ((graphIn_adm M 2 4 3 (by decide) (by decide) (by decide)).imp (equal M 5 3)).all 3
  obtain ⟨g,gq,h,s⟩ := p₀.loc.choice _ pred _ p₀.crit _ bq _ fq (by
    intro i ik
    have iq := p₀.loc.trans _ p₀.crit _ ik
    by_cases r : M.mem i D
    · exact ⟨_,edge_mem t fb (m.2.map.2 _ r).2,fun z zq e =>
        map_at m.2.map ((graphIn_iff p₀.loc.trans fq iq zq).mp e)⟩
    refine ⟨_,fb,fun z zq e => ?_⟩
    exact (r (pair_domain m.2.map ((graphIn_iff p₀.loc.trans fq iq zq).mp e)).1).elim)
  have mg : M.Map g κ Q :=
    ⟨h.1,fun _ k => ⟨p₀.loc.trans _ bq _ (h.2 _ k).1,(h.2 _ k).2⟩⟩
  have w := triple_in al al al
  obtain ⟨r,k,v,z⟩ := p₀.cube.realize (p₀.cube.meet w (p₀.cube.valid w 0 u)
    (p₀.atomic w 0 0 (p₀.total gq mg al) u true)) w
  have i := p₀.loc.trans _ p₀.crit _ (k 0)
  exact ⟨g,gq,mg,z.mpr (s _ (k 0) _ (pair_domain m.2.map v).2
    ((graphIn_iff p₀.loc.trans fq i (pair_domain m.2.map v).2).mpr v))⟩

theorem total_term (xp : M.mem x P) :
    ∃ f a, M.mem f Q ∧ M.Map f κ Q ∧ M.mem a Λ ∧ ev M G f a = x := by
  obtain ⟨f,a,u,rfl⟩ := p₀.term xp
  obtain ⟨g,gq,m,e⟩ := p₀.extend_input u
  exact ⟨_,_,gq,m,u.2.1,e⟩
end Plane
end IU13B1.Neeman
