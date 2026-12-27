import ProductPatterns1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Z S B L C j R T U : M.obj}

/-- Simultaneous for all hosts in the input family. Neither the table
    nor its colours depend on a guest or on an alleged embedding. -/
theorem omit_patterns (cp : M.CountablePower M.K) (missing : MissingTables M)
    (family : HostFamily M Z) (small : M.AtMost Z M.K) :
    MissesPatterns M Z := by
  obtain ⟨S,h⟩ := rows_exist M M.K
  obtain ⟨B,b,w,q⟩ := list_probes cp h family small
  obtain ⟨L,C,j,a⟩ := alphabet_exists cp h w b
  obtain ⟨R,d,c⟩ := alphabet_decoder a
  obtain ⟨T,rank,z⟩ := missing
  obtain ⟨U,m,miss⟩ := z _ d
  refine ⟨_,_,rank,m,?_⟩
  rintro G s pg ⟨H,t,f,hz,e⟩
  obtain ⟨W,hw,ew,probe⟩ := pg.lift rank e
  obtain ⟨V,hv,P,g,hp,ep,mg,read⟩ := q H t hz W hw ew
  obtain ⟨n,D,X,hn,hn',p,mx,x⟩ := probe _ hp ep
  obtain ⟨l,ml,o⟩ := a.labels hv p mx mg
  obtain ⟨r,b,re,no⟩ := miss _ hn _ ml
  obtain ⟨⟨mr,_⟩,hb⟩ := (rank _ hn).2.1.row re
  obtain ⟨u,mu,eu⟩ := precompose mr ml
  apply no _ mu eu
  apply (c _ _ ((h _).mpr ⟨_,hn,mu⟩) (m.2 _ hb).1).mpr
  obtain ⟨y,_,hy,_⟩ := o _ (mr.2 _ hn').1
  rw [← eu _ hn'] at hy
  refine ⟨_,_,_,(mu.2 _ hn').2,hy,?_⟩
  intro k hk
  obtain ⟨A,v,ma,ev,ea,lo,hi⟩ := x r b re _ hk
  obtain ⟨t',mt,et⟩ := precompose ma mg
  have output := read _ _ _ _ hn ma ((raw_word_value H hn ma).mpr ev) mt ((along ma mg mt).mpr et)
  have bit := a.read_digit hv mu mt (k := k) (fun i h' => by
    obtain ⟨z,mz,qz,u⟩ := o _ (mr.2 _ h').1
    rw [← eu i h'] at qz
    exact ⟨_,mz,qz,by rw [et _ h',ea _ h',u _ hk]⟩) hk
  exact ⟨fun j => bit.mpr (output.1 (lo j)),fun j => hi (output.2 (bit.mp j))⟩

theorem cohen_omission (E : CohenExtension.{0}) (raw : E.relationNames) (pr : E.Preserves)
    (Z : E.extension.obj) (family : HostFamily E.extension Z) :
    E.extension.AtMost (E.extension.power E.extension.K) Z ∨
      MissesPatterns E.extension Z := by
  obtain ⟨split,tables⟩ := cohen_tables E raw pr
  rcases split Z with e|e
  · exact .inr (omit_patterns (continuum_power _ (extension_continuum E)) tables family e)
  exact .inl e

end IU1796.Lower
