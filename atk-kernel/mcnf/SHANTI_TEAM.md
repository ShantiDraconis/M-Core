# Shanti Draconis — integração da equipe e execução

O registro existente de 142 IDs foi preservado, incluindo propostas e funções
sobrepostas. Adicionados oito contratos operacionais SDX01–SDX08. Não são 150
processos de IA independentes. As 18 funções fora do escopo científico continuam
adiadas. O despacho de 132 IDs produz pacotes com as 34 missões; um agente
transversal pode receber várias, não é exigido executar todas para fechar uma rota.
O registro anterior pode estar desatualizado; sua categoria é preservada como
previous_status, não como prova de execução.

## Executar
```sh
cd atk-kernel
node mcnf/director_team.mjs plan
node mcnf/director_team.mjs probe
node mcnf/director_team.mjs job A45
# somente com executor autorizado já configurado:
node mcnf/director_team.mjs run /caminho/worker /caminho/saida-nova 132
```
O worker recebe JSON pelo stdin; retorna JSON pelo stdout. O diretor captura
exit code, timeout, stderr e resposta sem confiar nas conclusões. O comando
é sequencial e tem limite explícito, não ativa serviços pagos por conta própria.
Não é sandbox de segurança: execute workers isolados e sem credenciais de escrita
nas branches de certificação. Resultados não podem promover FINAL_ROOT.

A lógica de despacho e os probes determinísticos foram executados no runtime JS
da ferramenta; CLI Node, runner legado, workers de IA e Lean não foram executados.
Os probes incluem: exclusão modular para triplos fixos de expoentes em Beal,
contagem exata de pontos de E32 e identidade de Jacobi em base de R³.
São resultados finitos/locais; nenhum certifica uma conjectura. A branch de
direção não sofreu merge automático de outras branches nem alteração de portões.
