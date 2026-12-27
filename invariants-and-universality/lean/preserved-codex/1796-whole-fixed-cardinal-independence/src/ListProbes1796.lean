import ProbeBooks1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Z B S : M.obj}

def Probes (M : ZFCModel.{0}) (Z B : M.obj) :=
  ∀ (G : GroupCode M) s, M.mem (diagram G s) Z →
    ∀ V, M.mem V s → M.mem G.id V → ∃ R, M.mem R B ∧
      CoversProbe M G.carrier G.mul G.id M.empty M.omega M.K s V R

/-- Choice is applied twice internally. The union of the chosen probe
    books for the whole list is one bounded set. -/
theorem list_probes (cp : M.CountablePower M.K) (w : Rows M M.K S)
    (family : HostFamily M Z) (small : M.AtMost Z M.K) :
    ∃ B, M.AtMost B M.K ∧ M.sub B (M.power S) ∧ Probes M Z B := by
  obtain ⟨U,u⟩ := M.map_space M.K (M.power S)
  obtain ⟨D,d⟩ := M.relate Z U (push M.empty (push M.omega (M.env M.K)))
    (fun s => ∃ A m e i t, Components M (s 0) A m e i t ∧
      ProbeBook M A m e (s 2) (s 3) (s 4) t (s 1))
    (by unfold Components
        repeat first | apply dBook | apply D.orderedEq | apply D.both | apply D.some)
  change M.Rel Z U D (fun z F => ∃ A m e i t, Components M z A m e i t ∧
    ProbeBook M A m e M.empty M.omega M.K t F) at d
  obtain ⟨g,m,b⟩ := ZFCModel.select d (fun z hz => by
    obtain ⟨G,s,rfl,a,h⟩ := family _ hz
    obtain ⟨F,mg,p⟩ := probe_book cp w a h
    exact ⟨F,(u _).mpr mg,_,_,_,_,_,components_iff.mpr rfl,p⟩)
  have get (z) (h : M.mem z Z) := (u _).mp (m.2 _ h).1
  obtain ⟨C,c⟩ := M.cartesian Z M.K
  obtain ⟨r,l⟩ := M.relate C (M.power S) (M.env g)
    (fun s => ∃ z i F, s 0 = M.ordered z i ∧ M.atPair (s 2) z F ∧ M.atPair F i (s 1))
    (by sets16410)
  change M.Rel C (M.power S) r
    (fun p R => ∃ z i F, p = M.ordered z i ∧ M.atPair g z F ∧ M.atPair F i R) at l
  obtain ⟨f,k,e⟩ := ZFCModel.select l (fun p hp => by
    obtain ⟨z,i,hz,hi,rfl⟩ := (c _).mp hp
    have t := (get _ hz).2 _ hi
    exact ⟨_,t.1,_,_,_,rfl,(m.2 _ hz).2,t.2⟩)
  obtain ⟨B,v,q⟩ := range_map k
  refine ⟨B,ZFCModel.trans v (prod_size M.laws.K_spec.1 c small (M.refl_bound _)),?_,?_⟩
  · intro R h
    obtain ⟨_,hp,rfl⟩ := (q _).mp h
    exact (k.2 _ hp).1
  intro G s hz V hV ev
  obtain ⟨A,o,u',j,t,h,r⟩ := b _ hz
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_inj (components_iff.mp h)
  obtain ⟨i,R,hi,p,a⟩ := r _ hV ev
  have hc := prod_hit c hz hi
  obtain ⟨z,i',F,hz',hf,hp⟩ := e _ hc
  obtain ⟨rfl,rfl⟩ := ordered_inj hz'
  rw [← map_at m hf] at hp
  exact ⟨_,(q _).mpr ⟨_,hc,(map_at (get _ hz) hp).symm.trans (map_at (get _ hz) p)⟩,a⟩

end IU1796.Lower
