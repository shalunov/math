import IU841Coin844
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}

open IU842 (mass)
variable {T A B : M}
variable {P p t U V W J R : M}
variable {F : M}
open IU844 (Maps App Graph)
variable {i j k b Z D : M}


theorem sublawExchange (h : d.Inputs K) (hl : d.fair L) (rep : d.represented R)
    (small : ∀ v, ap R d.Y v → le v d.I) (ev : d.event J)
    (row : d.row L R J x) (col : d.col L R J y) : x = y := by
  obtain ⟨lr,ρ,lρ,trace⟩ := rep
  obtain ⟨m,lm,ext,mono⟩ := completion h ρ lρ
  have sm : Small d m := by
    intro v cv
    obtain ⟨a,⟨_,ya⟩,_⟩ := lr.1.2 _ (subRefl d.Y)
    exact apUnique lm.1 (ext _ _ (h.traceMass lρ trace ya)) cv ▸ small _ ya
  have pull : d.pull m R := by
    intro A B v ay ib
    have bc := invInside h.quotientMap (show IU842.inverseImage d.q A B from ib)
    obtain ⟨u,⟨nu,au⟩,_⟩ := lr.1.2 _ ay
    obtain ⟨w,⟨nw,bw⟩,_⟩ := lm.1.2 _ bc
    obtain ⟨D,E',du,eu,di,ie⟩ := trace _ _ au
    have same := h.anti nu nw
      (mono _ _ _ _ (ext _ _ du) bw (fun _ k => (ib _).mpr (di _ k)))
      (mono _ _ _ _ bw (ext _ _ eu) (fun i k => by
        obtain ⟨j,ij,ja⟩ := (ib _).mp k
        exact ie i j ij ja))
    subst w
    exact ⟨fun e => apUnique lr.1 au e ▸ bw,fun e => apUnique lm.1 bw e ▸ au⟩
  obtain ⟨G,gg,eq⟩ := h.squareEvent ev
  exact squareExchange h hl lm sm gg (h.rowPull pull ev eq row) (h.colPull pull eq col)

theorem hitColumn (h : d.Inputs K) (hl : d.fair L) (la : d.finite A)
    (test : d.test L T) (ev : d.event J)
    (eq : ∀ x y, ap J x y ↔ E x d.C ∧ d.hit T x y) : d.col L A J d.O := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨G,gg,eg⟩ := h.verticalSet T
  apply colZero h hl A la J ev
  intro y yy
  obtain ⟨f,ff,inj⟩ := (h.fibers _ yy).2
  obtain ⟨B,bb⟩ := (zf842 h.zf).sep d.C (fun x => IU842.G d.q x y) (by fm)
  have bc : sub B d.C := fun _ e => ((bb _).mp e).1
  have eb : el B = fun x => ap d.q x y := funext fun _ => propext
    ((bb _).trans ⟨And.right,fun e => ⟨(apTyped h.quotientMap.1 e).1,e⟩⟩)
  have fb : fn (el B) d.N f := by rw [eb]; exact ff
  have zero := countableNull h hl _ gg B bc f fb inj (fun t tb =>
    (verticalNull h hl _ test t (bc _ tb)).mono (fun x e => (eg x t).mp e))
  apply zero.mono
  intro x xy
  obtain ⟨xc,t,ty,rect⟩ := (eq _ _).mp xy
  have tc := (apTyped h.quotientMap.1 ty).1
  exact ⟨t,(bb _).mpr ⟨tc,ty⟩,(eg _ _).mpr ⟨xc,tc,rect⟩⟩

theorem sublawTest (h : d.Inputs K) (hl : d.fair L) (rep : d.represented R)
    (small : ∀ v, ap R d.Y v → le v d.I) (test : d.test L T) :
    d.AE L (fun x => read R (d.hit T x) d.O) ∧ d.score L R T d.O := by
  obtain ⟨J,ev,eq⟩ := h.hitEvent T
  obtain ⟨x,row⟩ := rows h hl R rep.1 J ev
  have zero := sublawExchange h hl rep small ev row (hitColumn h hl rep.1 test ev eq)
  subst x
  refine ⟨(rowNull h hl _ rep.1 _ ev row).mono ?_,Data.scoreOfRow eq row⟩
  intro x xc re
  have same : ap J x = d.hit T x := funext fun _ =>
    propext ((eq _ _).trans (and_iff_right xc))
  exact same ▸ re
end
end IU841.Link
