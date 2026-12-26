import IU845PushFair
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}
attribute [local instance] IU844.donorStructure
variable {S E ν T U σ : M}


theorem returnValue (Z : ZF M) (iso : IU844.CantorIso w C c f g)
    (gen : IU844.GeneratedBy w C E (IU842.opens w C))
    (bor : IU844.Borel w c D') (law : IU844.FiniteLaw w c D' ρ)
    (push : IU844.PushLaw E g ρ ν) (av : At ρ A v) (pre : IU844.Preimage f A B) :
    At ν B v := by
  have ad := law.2.1.domain av
  have be := (iso.decMap (sameZF Z) bor gen).2 A B ad pre
  refine (push.2 B A v be ?_).mpr av
  intro a
  constructor
  · intro aa
    obtain ⟨x,ax⟩ := iso.enc.1.total (bor.1.2.1 A ad a aa)
    exact ⟨x,(pre x).mpr ⟨a,aa,(iso.inv x a).mpr ax⟩,ax⟩
  · rintro ⟨x,xb,ax⟩
    exact (pre.iff_of_app iso.dec ((iso.inv x a).mpr ax)).mp xb

theorem returnPart (Z : ZF M) (s : Scope w C μ z o Y q)
    (iso : IU844.CantorIso w C c f g)
    (gen : IU844.GeneratedBy w C E (IU842.opens w C)) (dom : ∀ A, A ∈ₘ E ↔ Borel w C A)
    (mp : IU844.Maps p c Y)
    (eq : ∀ x a y, At f x a → (At q x y ↔ At p a y))
    (yo : At τ Y o) (part : IU844.HasPart w c Y p τ) : PositivePart w C z o Y q τ := by
  have zf := sameZF Z
  obtain ⟨σ,⟨⟨P,pw,ls⟩,ρ,⟨D,bor,lr⟩,rep⟩,⟨m,ym,⟨i,im⟩⟩,le⟩ := part
  have vy : Sub Y Y := fun _ h => h
  have mo : Sub m o := le _ _ _ vy ym yo
  have bnd : ∀ r, r ∈ₘ m → Frac w r := fun r h => (s.2.2.2.2.1 r).mp (mo r h)
  have lawσ := lawIn Z s.1 (P := fun A => Sub A Y) pw ls ym bnd
  have cm : At ρ c m := by
    obtain ⟨A,v,pa,yv,B,T,_,at',_,tv⟩ := rep Y vy
    have ta : IU844.Sub T c := bor.1.2.1 T (lr.2.1.domain tv)
    have e := mp.pre_full.unique pa zf
    have ct : IU844.Sub c T := e.symm ▸ at'
    exact zf.extSub ta ct ▸ ls.2.1.unique yv ym ▸ tv
  obtain ⟨ν,lv,push⟩ := (iso.encMap zf bor gen).push zf gen.1 lr
  have cm' := (push.2 C c m gen.1.1 iso.enc.pre_full).mpr cm
  have lawν := lawIn Z s.1 dom lv cm' bnd
  refine ⟨σ,ν,m,⟨lawν,lawσ,?_⟩,ym,fun e => s.2.2.2.1 i (e ▸ im),mo,le⟩
  intro A ay
  obtain ⟨S,v,ps,av,B,T,bs,st,bv,tv⟩ := rep A ay
  obtain ⟨R,pr⟩ := zf.preimage iso.dec.1 S
  obtain ⟨X,px⟩ := zf.preimage iso.dec.1 B
  obtain ⟨U,pu⟩ := zf.preimage iso.dec.1 T
  have xv := returnValue Z iso gen bor lr push bv px
  have uv := returnValue Z iso gen bor lr push tv pu
  refine ⟨R,v,?_,⟨fun x h => iso.dec.1.domain ((pr x).mp h).choose_spec.2,
    X,U,(lawν.1.pair xv).1,(lawν.1.pair uv).1,px.mono pr bs,pr.mono pu st,xv,uv⟩,av⟩
  intro x
  constructor
  · intro xr
    obtain ⟨a,sa,xa⟩ := (pr x).mp xr
    obtain ⟨y,ya,ay'⟩ := (ps a).mp sa
    exact ⟨iso.dec.1.domain xa,y,(eq _ _ _ xa).mpr ay',ya⟩
  · rintro ⟨xc,y,xy,ya⟩
    obtain ⟨a,xa⟩ := iso.dec.1.total xc
    exact (pr x).mpr ⟨a,(ps a).mpr ⟨y,ya,(eq _ _ _ xa).mp xy⟩,xa⟩
end IU845.Join
