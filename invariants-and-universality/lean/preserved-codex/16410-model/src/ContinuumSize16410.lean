import InternalSize16410
import OmegaPair16410

/-! Internal coding of countable sequences of subsets of ω by a subset of ω. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410
open ZFCModel
universe u
variable (M : ZFCModel.{u})

theorem ZFCModel.map_ext {A B f g : M.obj} (hf : M.Map f A B) (hg : M.Map g A B)
    (he : ∀ x, M.mem x A → M.app f x = M.app g x) : f = g := by
  apply M.laws.ext
  intro z
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := hf.1 _ h
    rw [e,he _ hx]
    exact (hg.2 _ hx).2
  · intro h
    obtain ⟨x,hx,e⟩ := hg.1 _ h
    rw [e,← he _ hx]
    exact (hf.2 _ hx).2

theorem ZFCModel.constants {k F : M.obj} (hF : ∀ f, M.mem f F ↔ M.Map f M.omega k) :
    M.AtMost k F := by
  obtain ⟨r,hr⟩ := M.relate k F (M.env M.empty)
    (fun s => M.atPair (s 1) (s 2) (s 0)) (by sets16410)
  apply disjoint_codes hr
  · intro x hx
    obtain ⟨a,ha⟩ := M.relate M.omega k (M.env x) (fun s => s 1 = s 2) (by sets16410)
    obtain ⟨g,hg,he⟩ := select ha fun _ _ => ⟨x,hx,rfl⟩
    have h : M.app g M.empty = x := he _ M.laws.infinity.1.1
    exact ⟨g,(hF g).mpr hg,h ▸ (hg.2 _ M.laws.infinity.1.1).2⟩
  · intro x y z _ _ hz hx hy
    have g := (hF _).mp hz
    exact (map_at g hx).symm.trans (map_at g hy)

theorem continuum_power {k : M.obj} (hc : M.Equinum (M.power M.omega) k) :
    M.CountablePower k := by
  obtain ⟨F,hF⟩ := M.map_space M.omega k
  refine ⟨F,hF,antisymm (ZFCModel.trans ?_ (small_of_equinum hc)) (M.constants hF)⟩
  obtain ⟨a,ha,i,o⟩ := hc
  obtain ⟨b,hb,j,_,_⟩ := inverse ha i o
  obtain ⟨A,hA⟩ := M.cartesian M.omega M.omega
  obtain ⟨d,hd,inj⟩ := M.omega_square hA
  let bit (f z : M.obj) := ∃ l n m x y, M.atPair d l z ∧ l = M.ordered n m ∧
    M.atPair f n x ∧ M.atPair b x y ∧ M.mem m y
  obtain ⟨r,hr⟩ := M.relate F (M.power M.omega) (push d (push b (M.env M.omega)))
    (fun s => ∀ z, M.mem z (s 4) → (M.mem z (s 1) ↔ ∃ l n m x y,
      M.atPair (s 2) l z ∧ l = M.ordered n m ∧ M.atPair (s 0) n x ∧
      M.atPair (s 3) x y ∧ M.mem m y)) (by sets16410)
  change M.Rel F (M.power M.omega) r
    (fun f code => ∀ z, M.mem z M.omega → (M.mem z code ↔ bit f z)) at hr
  have decode (f) (hf : M.Map f M.omega k) (n m) (hn : M.mem n M.omega)
      (hm : M.mem m M.omega) :
      bit f (M.app d (M.ordered n m)) ↔ M.mem m (M.app b (M.app f n)) := by
    have t := (hA _).mpr ⟨n,m,hn,hm,rfl⟩
    constructor
    · rintro ⟨l,u,v,x,y,p,e,q,w,h⟩
      have eq := inj _ _ (pair_domain hd p).1 t (map_at hd p)
      obtain ⟨ex,ey⟩ := ordered_inj (M := M) (eq.symm.trans e)
      subst u v
      rw [map_at hf q,map_at hb w]
      exact h
    · intro h
      exact ⟨_,_,_,_,_,(hd.2 _ t).2,rfl,(hf.2 _ hn).2,(hb.2 _ (hf.2 _ hn).1).2,h⟩
  apply disjoint_codes hr
  · intro f _
    obtain ⟨c,hc⟩ := M.cut M.omega (push f (push d (M.env b)))
      (fun s => ∃ l n m x y, M.atPair (s 2) l (s 0) ∧ l = M.ordered n m ∧
        M.atPair (s 1) n x ∧ M.atPair (s 3) x y ∧ M.mem m y) (by sets16410)
    exact ⟨c,(M.laws.power_spec _ _).mpr (fun z hz => ((hc _).mp hz).1),
      fun z hz => ⟨fun h => ((hc z).mp h).2,fun h => (hc z).mpr ⟨hz,h⟩⟩⟩
  · intro f g c hf hg _ u v
    have a := (hF _).mp hf
    have a' := (hF _).mp hg
    apply M.map_ext a a'
    intro n hn
    apply j _ _ (a.2 _ hn).1 (a'.2 _ hn).1
    apply M.laws.ext
    intro m
    by_cases hm : M.mem m M.omega
    · have t := (hd.2 _ ((hA _).mpr ⟨n,m,hn,hm,rfl⟩)).1
      exact (decode f a n m hn hm).symm.trans (((u _ t).symm.trans (v _ t)).trans
        (decode g a' n m hn hm))
    · exact ⟨fun h => (hm ((M.laws.power_spec _ _).mp (hb.2 _ (a.2 _ hn).1).1 _ h)).elim,
        fun h => (hm ((M.laws.power_spec _ _).mp (hb.2 _ (a'.2 _ hn).1).1 _ h)).elim⟩

theorem metrizable_size (k : M.obj) (hc : M.Equinum (M.power M.omega) k)
    (G : GroupCode M) (t : M.obj) (h : MetrizableSIN G t) (w : WeightLE G t k) :
    M.AtMost G.carrier k :=
  metrizable_closed_size h w (continuum_power M hc)

end IU16410
