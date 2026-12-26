import IU844Reserve
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b D F G r t s p i j n k x d m H code S Z f y z u V T h q τ A g : M}
set_option maxHeartbeats 28500000
set_option maxRecDepth 7300

theorem ZF.le_lt (zf : ZF M) (hw : Omega w) (nw : n ∈ᵐ w) (mw : m ∈ᵐ w)
    (dw : d ∈ᵐ w) (le : Sub n m) (lt : m ∈ᵐ d) : n ∈ᵐ d :=
  ((zf.natLE hw nw mw).1 le).elim
    (fun h => zf.transitiveNat hw dw m lt n h) (fun h => h.symm ▸ lt)

namespace Forest
variable (a : Forest w c b S Z D code H z T)
include a

theorem dichotomy (pay : SparsePayoff w c q τ A g D code Z)
    (lim : Limits w c S D code z T h) (rc : r ∈ᵐ c)
    (travel : Travels w c S D code z T r f F t)
    (nw : n ∈ᵐ w) (xw : x ∈ᵐ w) (hy : App h n y) (yx : y ∈ᵐ x) :
    MatchValue w D code F t n x ∨ Reserved w c S D code z T n x r := by
  have mf := travel.2.2.1
  obtain ⟨j,jw,it⟩ := mf.interval a.zf a.hw (a.toArena.valid pay travel.2).2.1 xw
  let R := fun l => Sub n l ∧ ∃ d u, Cell w c S D code z T l r d u ∧ j ∈ᵐ d
  obtain ⟨X,hX⟩ := a.zf.sep R w (by
    unfold R Sub
    repeat' first | apply FO.cell | in_step)
  have ne : InhabitedSet X := by
    obtain ⟨l,lw,nl,jl⟩ := a.zf.upper a.hw nw jw
    obtain ⟨d,u,cu,_⟩ := a.cells lw rc
    exact ⟨l,(hX l).2 ⟨lw,nl,d,u,cu,a.zf.le_lt a.hw jw lw cu.1.2.1 jl cu.1.1⟩⟩
  obtain ⟨l,lx,minl⟩ := a.zf.minimum a.hw (s := X) (fun k hk => ((hX k).1 hk).1) ne
  obtain ⟨lw,nl,d,u,cu,jd⟩ := (hX l).1 lx
  have lt : n ∈ᵐ l := by
    rcases (a.zf.natLE a.hw nw lw).1 nl with h|h
    · exact h
    · subst l
      have seen : Seen w c S D code z T n r x := ⟨d,u,f,F,t,cu,travel,j,jd,it.1⟩
      exact absurd (lim.2 n y hy r x rc seen) (a.zf.asymm yx)
  rcases a.zf.naturalCases a.hw lw with e|⟨m,mw,sl⟩
  · exact absurd lt (e n)
  have nm := (a.zf.natLE a.hw nw mw).2 ((sl n).1 lt)
  obtain ⟨i,s,cs,_⟩ := a.cells mw rc
  have ji : ¬ j ∈ᵐ i := fun h => a.zf.not_mem_self m
    (minl m ((hX m).2 ⟨mw,nm,i,s,cs,h⟩) m sl.mem)
  rcases a.zf.trichotomy a.hw cs.1.2.1 jw with h|h|h
  · exact .inr ⟨f,F,t,j,travel,it,m,l,i,s,d,u,mw,nm,sl,cs,cu,h,jd⟩
  · subst j
    obtain ⟨v,e,tag,se,vt⟩ := cs.1.2.2.2 f F t travel.2 (travel.1.2 m i s mw cs)
    obtain ⟨a',sa',_⟩ := a.hw.1.2 n nw
    have ne' : n ∈ᵐ e := (se n).2 ((a.zf.natLE a.hw nw mw).1 nm)
    exact .inl ⟨i,it,v,a',tag,sa',vt.shorten (a.zf.succSub a.hw (a.zf.smem a.hw mw se) sa' ne')⟩
  · exact absurd h ji

end Forest

theorem often_or {v : M} {P Q : M → M → Prop} (zf : ZF M) (hw : Omega w)
    (mv : Maps v w w) (mh : Maps h w w)
    (bad : ¬ EventualLE w v h)
    (dich : ∀ n x y, n ∈ᵐ w → x ∈ᵐ w → App h n y → y ∈ᵐ x → P n x ∨ Q n x) :
    Often w P v ∨ Often w Q v := by
  by_cases p : Often w P v
  · exact .inl p
  unfold Often at p
  obtain ⟨k,no⟩ := not_forall.mp p
  obtain ⟨kw,no⟩ := not_imp.mp no
  right
  intro i iw
  obtain ⟨j,jw,kj,ij⟩ := zf.upper hw kw iw
  obtain ⟨n,nw,jn,x,y,vx,hy,yx⟩ := not_eventually zf hw mv mh bad jw
  exact ⟨n,x,nw,ij.trans jn,vx,(dich n x y nw (mv.2 n x nw vx) hy yx).resolve_left
    (fun a => no ⟨n,x,nw,kj.trans jn,vx,a⟩)⟩
end IU844
