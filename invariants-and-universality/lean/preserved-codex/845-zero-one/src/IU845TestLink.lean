import IU845PullTest
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}

variable {H T U ν I N : M}

theorem Chart.test (ch : Chart w C c f g) (Z : ZF M) (hw : Omega w)
    (ez : EmptySet z) (fair : Fair w C o μ) (link : CoinLink f μ ν)
    (ht : IU844.Test w c ν T) :
    ∃ N, Test w C μ z N ∧ ∀ x y a b, At f x a → At f y b →
      (At N x y ↔ ∀ n U, At T n U → At U a b) := by
  obtain ⟨I,pos,gt,lev⟩ := ht
  have idx (n : M) : n ∈ₘ I ↔ n ∈ₘ w ∧ n ≠ z := by
    refine (pos n).trans (and_congr_right fun _ => ?_)
    exact ⟨fun ⟨i,h⟩ e => ez i (e ▸ h),fun ne => Classical.byContradiction
      fun h => ne (Z.emptyEq (fun i hi => h ⟨i,hi⟩) ez)⟩
  let P (n H : M) := ∃ U, At T n U ∧ Pull C f U H
  have d : D (fun v : Fin 2 → M => P (v 0) (v 1)) := by
    unfold P Pull Relation
    by_formula
  have levels {n H} (ni : n ∈ₘ I) (p : P n H) : Level w C μ n H := by
    obtain ⟨U,u,h⟩ := p
    exact ch.level Z hw fair link ((idx n).mp ni).1 h (lev n U ni u)
  obtain ⟨F,hF,e⟩ := Z.formGraph I P (OpenSquare w C) d (by
    intro n ni
    obtain ⟨U,nu⟩ := gt.total ni
    obtain ⟨H,p,uniq⟩ := ch.pull Z U
    refine ⟨H,⟨U,nu,p⟩,?_⟩
    rintro S ⟨V,nv,s⟩
    exact uniq S (gt.unique nv nu ▸ s)) (fun _ ni _ p => (levels ni p).1)
  have gF : Graph F (fun n => n ∈ₘ w ∧ n ≠ z) (OpenSquare w C) := by
    refine ⟨?_,fun i hi => hF.2 i ((idx i).mpr hi)⟩
    intro t tf
    obtain ⟨n,H,ni,oh,op⟩ := hF.1 t tf
    exact ⟨n,H,(idx n).mp ni,oh,op⟩
  let R (x y : M) := ∀ n H, At F n H → At H x y
  have dr : D (fun v : Fin 2 → M => R (v 0) (v 1)) := by unfold R; by_formula
  obtain ⟨N,hN,un⟩ := Z.relation C C R dr
  refine ⟨N,⟨hN,F,gF,fun n H h => levels (hF.pair h).1 ((e n (hF.pair h).1 H).mp h),un⟩,?_⟩
  intro x y a b xa yb
  refine (un x y (ch.mf.1.domain xa) (ch.mf.1.domain yb)).trans ?_
  constructor
  · intro xy n U nu
    have ni := gt.domain nu
    obtain ⟨H,nh⟩ := hF.get ni
    obtain ⟨V,nv,p⟩ := (e n ni H).mp nh
    exact gt.unique nv nu ▸ (p.2 _ _ _ _ xa yb).mp (xy n H nh)
  · intro ab n H nh
    obtain ⟨U,nu,p⟩ := (e n (hF.pair nh).1 H).mp nh
    exact (p.2 _ _ _ _ xa yb).mpr (ab n U nu)

theorem Chart.raw (ch : Chart w C c f g) (Z : ZF M) (s : Scope w C μ z o Y q)
    (link : CoinLink f μ ν) (back : CoinLink g ν μ)
    (mp : IU844.Maps p c Y)
    (eq : ∀ x a y, At f x a → (At q x y ↔ At p a y))
    (raw : RawZero w C μ z Y q τ) : IU844.RawZero w c ν p τ := by
  intro T ht
  have ez := s.2.2.2.1
  obtain ⟨N,hn,e⟩ := ch.test Z s.1 ez s.2.2.2.2.2.1 link ht
  obtain ⟨E,_,ezero,cover⟩ := raw N hn
  obtain ⟨S,pre⟩ := (sameZF Z).preimage ch.mg.1 E
  refine ⟨S,⟨z,back _ _ _ ezero pre,ez⟩,?_⟩
  intro a ac nas
  obtain ⟨x,ax⟩ := ch.mg.1.total ac
  have xc := ch.mg.2 a x ac ax
  have xa := (ch.inv _ _).mpr ax
  have nxe := fun xe => nas ((pre.iff_of_app ch.mg ax).mpr xe)
  obtain ⟨A,im,az⟩ := Classical.byContradiction
    (show ¬ ¬ Score C Y q τ N x z from fun h => nxe (cover x xc h))
  obtain ⟨B,sec⟩ := Z.sep c (fun b => ∀ n U, At T n U → At U a b) (by
    change D (fun v : Fin 1 → M => ∀ n U, At T n U → At U a (v 0))
    by_formula)
  refine ⟨B,sec,A,?_,z,az,ez⟩
  intro y
  refine (im y).trans ?_
  constructor
  · rintro ⟨_,t,tc,xt,ty⟩
    obtain ⟨b,tb⟩ := ch.mf.1.total tc
    exact ⟨b,(sec b).mpr ⟨ch.mf.2 _ _ tc tb,(e _ _ _ _ xa tb).mp xt⟩,(eq _ _ _ tb).mp ty⟩
  · rintro ⟨b,bb,by'⟩
    obtain ⟨bc,ab⟩ := (sec b).mp bb
    obtain ⟨t,bt⟩ := ch.mg.1.total bc
    have tb := (ch.inv _ _).mpr bt
    exact ⟨mp.2 _ _ bc by',t,ch.mf.1.domain tb,(e _ _ _ _ xa tb).mpr ab,(eq _ _ _ tb).mpr by'⟩
end IU845.Join
