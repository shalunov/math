import IU13BSecondRate

namespace IU13B.ModelBT.Wadge.Rank.Successor
open IU16410 IU16410.ZFCModel IU11121.Forcing Line.Lz Line.Dyad
open IU13B2.Dyadic IU13B1.Large
variable {M E : ZFCModel.{0}} {P V T X p q x y i j A B α β : M.obj} {G : Set M.obj}
set_option maxHeartbeats 1600000

variable {r s k l n u v w a b c h H K Z : M.obj}

open IU16410.ZFCModel.Bank13B2 Projective
variable {D : Stock M} {f t J : M.obj} {m : M.Map f (C M) (C M)}
  {e : Inclusion M E} {R Z₁ : E.obj}

variable {V' B' T' K' H' j' : E.obj}

theorem zero (g : Generic (IU13B2.Dyadic.first M) G) (d : Follows e G R)
    (s : Stream E R) (hj : E.mem j' E.omega) (k : TailSet E E.omega (C E) R j' K')
    (h : ExtensionMap E E.omega (C E) R j' H') (x : E.obj)
    (hx : E.mem x K') (v : Eventually E E.omega x) : E.app H' x = E.empty := by
  obtain ⟨a,u,y,rfl⟩ := old e ((k _).mp hx).1 v
  obtain ⟨z,mz,p,hp,w⟩ := generic_value g u
  have eq := fixed_value (g.valid _ hp) w y
  obtain ⟨n,hn,b⟩ := d p hp a z w
  rw [eq,e.zero] at b
  exact unique s hj hn (h.1.2 _ ((k _).mp hx).1).1 (zero_real E)
    (uniform s hj k h hx) b

theorem pieces (g : Generic (IU13B2.Dyadic.first M) G) (d : Follows e G R)
    (s : Stream E R) (l : Ledger E R V' B') (top : ∀ U, E.mem U T' ↔ CantorOpen E U) :
    ∀ j, E.mem j E.omega → ∃ K H, Entry E V' j K H ∧
      Closed E (C E) T' K ∧ Continuous E (C E) T' H ∧
      ∀ x, E.mem x K → Eventually E E.omega x → E.app H x = E.empty := by
  intro j hj
  obtain ⟨K,H,t,k,h⟩ := l.2 j hj
  exact ⟨K,H,t,closed s k top,continuous s hj h top,zero g d s hj k h⟩

theorem many (a : Prescriptions M P) (g : Generic (IU13B2.Dyadic.first M) G)
    (d : Follows e G R) (s : Stream E R) (l : Ledger E R V' B')
    (card : e.j M.omegaOne = E.omegaOne) :
    ∃ A, E.sub A E.omegaOne ∧ ¬E.AtMost A E.omega ∧
      ∀ i, E.mem i A → ∃ j, E.mem j E.omega ∧ Rank.Hit E (e.j P) V' j i := by
  obtain ⟨A,c⟩ := E.cut E.omegaOne (push E.omega (push (e.j P) (E.env V')))
    (fun v => ∃ j, E.mem j (v 1) ∧ Rank.Hit E (v 2) (v 3) j (v 0))
    (by apply ZFCModel.D.some; apply ZFCModel.D.both
        · apply ZFCModel.D.atom
        · apply hit_code)
  change ∀ i, E.mem i A ↔ E.mem i E.omegaOne ∧
    ∃ j, E.mem j E.omega ∧ Rank.Hit E (e.j P) V' j i at c
  have sub : E.sub A E.omegaOne := fun _ h => ((c _).mp h).1
  refine ⟨A,sub,?_,fun _ h => ((c _).mp h).2⟩
  intro small
  obtain ⟨b,hb,t⟩ := index_bound sub small
  rw [←card] at hb
  obtain ⟨β,y,rfl⟩ := (e.members _ _).mp hb
  obtain ⟨i,x,z,hi,n,u,_,p,hp,q⟩ := generic_hits a g y
  obtain ⟨j,hj,w⟩ := d _ hp _ _ q
  have xy := inputs (g.valid _ hp) q
  have ent : Entry E (e.j P) (e.j i) (e.j x) (e.j z) := by
    unfold Entry
    rw [←e.ordered,e.graph]
    exact u
  have hit := ledger_hit s l (real_image e xy.1) (real_image e xy.2) hj w ent
  exact n ((e.mem _ _).mp (t _ ((c _).mpr
    ⟨by rw [←card,e.mem]; exact hi,j,hj,hit⟩)))

end IU13B.ModelBT.Wadge.Rank.Successor
