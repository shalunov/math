import IUBankNames
/-! An internal sequence of names indexed by the full second uncountable
ordinal. Both the thinned sequence and the bounding function are in M. -/

set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel.Bank13B2
open IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}


variable {I P L f A N : M.obj}

def reduction (M : ZFCModel.{u}) (P L I a f : M.obj) :=
  M.Map f I (M.power P) ∧ ∀ i, M.mem i I → thin M P L a i (M.app f i)

def bounded (M : ZFCModel.{u}) (f b : M.obj) :=
  ∀ i U p, M.atPair f i U → M.mem p U → early M p b

theorem reduce_one (ho : OrderOn M P L) (hc : chain M P L)
    (hs : countableSupports M P) (hi : M.AtMost I M.omegaOne)
    (a : M.obj) :
    ∃ f b, reduction M P L I a f ∧ M.mem b M.omegaTwo ∧ bounded M f b := by
  obtain ⟨g,hg,q⟩ := thin_family ho I a
  obtain ⟨E,e,k,c⟩ := thin_total hc hi hg q
  obtain ⟨b,hb,t⟩ := support_bound hs e k
  refine ⟨g,b,⟨hg,q⟩,hb,?_⟩
  intro i U p u v
  have m := (pair_domain hg u).1
  rw [← map_at hg u] at v
  exact t _ (c i m p v)

theorem bounded_def (M : ZFCModel.{u}) (f b : Nat) :
    M.D (fun s => bounded M (s f) (s b)) := by
  unfold bounded early support
  int16410

theorem reduce_all (ho : OrderOn M P L) (hc : chain M P L)
    (hs : countableSupports M P) (hi : M.AtMost I M.omegaOne)
    (hN : M.Map N M.omegaTwo A) :
    ∃ F Y B, M.Map F M.omegaTwo Y ∧ M.Map B M.omegaTwo M.omegaTwo ∧
      ∀ x, M.mem x M.omegaTwo →
        reduction M P L I (M.app N x) (M.app F x) ∧ bounded M (M.app F x) (M.app B x) := by
  obtain ⟨Y,hY⟩ := M.map_space I (M.power P)
  let pred (x f : M.obj) := ∃ a, M.atPair N x a ∧ ∀ i U, M.atPair f i U → thin M P L a i U
  obtain ⟨r,hr⟩ := M.relate M.omegaTwo Y (push N (push P (M.env L)))
    (fun s => ∃ a, M.atPair (s 2) (s 0) a ∧ ∀ i U, M.atPair (s 1) i U →
      thin M (s 3) (s 4) a i U)
    (by
      apply D.some
      apply D.both
      · apply D.atPair
      apply D.every
      apply D.every
      apply D.imp
      · apply D.atPair
      apply thin_def)
  change M.Rel M.omegaTwo Y r pred at hr
  obtain ⟨F,hF,rel⟩ := select hr (fun x hx => by
    obtain ⟨f,hf,t⟩ := thin_family ho I (M.app N x)
    refine ⟨f,(hY _).mpr hf,_,(hN.2 _ hx).2,?_⟩
    intro i U e
    rw [← map_at hf e]
    exact t _ (pair_domain hf e).1)
  have good (x) (hx : M.mem x M.omegaTwo) :
      reduction M P L I (M.app N x) (M.app F x) := by
    have m := (hY _).mp (hF.2 _ hx).1
    obtain ⟨a,ha,t⟩ := rel _ hx
    rw [map_at hN ha]
    exact ⟨m,fun i h => t i _ (m.2 _ h).2⟩
  obtain ⟨s,ht⟩ := M.relate M.omegaTwo M.omegaTwo (M.env F)
    (fun v => ∃ f, M.atPair (v 2) (v 0) f ∧ bounded M f (v 1))
    (by apply D.some; apply D.both; apply D.atPair; apply bounded_def)
  change M.Rel M.omegaTwo M.omegaTwo s
    (fun x b => ∃ f, M.atPair F x f ∧ bounded M f b) at ht
  obtain ⟨B,hB,pr⟩ := select ht (fun x hx => by
    obtain ⟨g,hg⟩ := good _ hx
    obtain ⟨E,e,k,c⟩ := thin_total hc hi g hg
    obtain ⟨b,hb,t⟩ := support_bound hs e k
    refine ⟨b,hb,_,(hF.2 _ hx).2,?_⟩
    intro i U p u v
    have m := (pair_domain g u).1
    rw [← map_at g u] at v
    exact t _ (c i m p v))
  refine ⟨F,Y,B,hF,hB,fun x hx => ⟨good _ hx,?_⟩⟩
  obtain ⟨f,e,u⟩ := pr x hx
  rw [map_at hF e]
  exact u

end IU16410.ZFCModel.Bank13B2
